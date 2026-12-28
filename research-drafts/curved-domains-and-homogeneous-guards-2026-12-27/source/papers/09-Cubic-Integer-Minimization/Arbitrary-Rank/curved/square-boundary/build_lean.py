"""Build and replay the local Lean modules using the shared tools/lean workspace.

No package updates and no copy of Mathlib. Module artifacts and stamps stay
under .build/lean. Uses Linux fcntl to avoid colliding with another replay.
"""

import argparse
import fcntl
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
LAKE = REPO / "tools/lean"
OUT = HERE / ".build/lean"
SOURCE = HERE / "lean"
FREER = REPO / ("research/relational-possibility/"
                "Arithmetic-Geometry-of-Independently-Dilated-Polytopes/"
                "Arithmetic-Renormalization/lean/Arithmetic-Renormalization-Lean-Workspace")
UPSTREAM = "ArithRenorm.BookSpine.DPRM."
IMPORT = re.compile(r"^(?:(?:public|private|meta) )*import\s+([\w.]+)", re.M)
SEEN = {}
CHECKED = []
MATHLIB = set()


def paths(name):
    if name.startswith(UPSTREAM):
        root = FREER
    elif name.startswith("Squares."):
        root = SOURCE
    else:
        raise ValueError(f"Non-local proof module {name}")
    loc = Path(*name.split("."))
    f = root / loc.with_suffix(".lean")
    if not f.is_file():
        raise FileNotFoundError(f)
    return root, f, OUT / loc.with_suffix(".olean")


def dependencies(name):
    if name in SEEN:
        return
    root, src, obj = paths(name)
    imports = IMPORT.findall(src.read_text())
    local = [dep for dep in imports if dep.startswith(("Squares.", UPSTREAM))]
    for dep in local:
        dependencies(dep)
    external = [dep for dep in imports if dep not in local]
    MATHLIB.update(dep for dep in external if dep.startswith("Mathlib."))
    SEEN[name] = (root, src, obj, local, external)


def cap(args):
    wrapper = shutil.which("leancap-run")
    return ([wrapper] if wrapper else []) + args


def invoke(args, log):
    with log.open("w") as f:
        result = subprocess.run(cap(args), stdout=f, stderr=subprocess.STDOUT, cwd=LAKE)
    if result.returncode:
        print(log.read_text(), flush=True)
        raise SystemExit(result.returncode)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(name, search, force):
    root, src, obj, local, external = SEEN[name]
    obj.parent.mkdir(parents=True, exist_ok=True)
    stamp = obj.with_suffix(".verified")
    deps = [src, LAKE / "lean-toolchain", LAKE / "lake-manifest.json",
            LAKE / "lakefile.toml", *(SEEN[dep][2] for dep in local)]
    for dep in external:
        if dep.startswith("Mathlib."):
            part = Path(*dep.split(".")).with_suffix(".olean")
            match = next((p / part for p in search if (p / part).exists()), None)
            if not match:
                raise SystemExit(f"Missing {dep}. Run lake exe cache get {dep} from tools/lean.")
            deps.append(match)
    with obj.with_suffix(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        newest = max(f.stat().st_mtime_ns for f in deps)
        sig = digest(src)
        if (not force and obj.exists() and stamp.exists()
                and newest <= obj.stat().st_mtime_ns <= stamp.stat().st_mtime_ns
                and stamp.read_text().strip() == sig + " " + digest(obj)):
            return
        print("Checking", name, flush=True)
        # Concurrent source edits must not acquire a successful stamp.
        stage = OUT / ".pending" / obj.relative_to(OUT).parent
        stage.mkdir(parents=True, exist_ok=True)
        pending = stage / obj.name
        log = obj.with_suffix(".lean.log")
        invoke(["lean", "-R", str(root), "-o", str(pending), str(src)], log)
        if sig != digest(src) or newest != max(f.stat().st_mtime_ns for f in deps):
            raise SystemExit(f"Sources changed during compilation of {name}. Run again.")
        for path in stage.glob(obj.stem + ".*"):
            if path != pending:
                path.replace(obj.parent / path.name)
        pending.replace(obj)
        invoke(["leanchecker", name], obj.with_suffix(".checker.log"))
        if sig != digest(src) or newest != max(f.stat().st_mtime_ns for f in deps):
            raise SystemExit(f"Sources changed during replay of {name}. Run again.")
        tmp = stamp.with_suffix(".verified.tmp")
        tmp.write_text(sig + " " + digest(obj) + "\n")
        tmp.replace(stamp)
        CHECKED.append(name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", default=["Squares.Audit"])
    parser.add_argument("--force", action="store_true", help="replay even current modules")
    parser.add_argument("--imports", action="store_true", help="show Mathlib cache arguments")
    parser.add_argument("--in-lake", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    for name in args.modules:
        dependencies(name)
    if args.imports:
        print(" ".join(sorted(MATHLIB)))
        return
    if not args.in_lake:
        os.chdir(LAKE)
        os.execvp("lake", ["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()),
                           "--in-lake", *sys.argv[1:]])
    search = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep)]
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [OUT, *search]))
    for name in SEEN:
        build(name, search, args.force)
    for name, (_, _, obj, _, _) in SEEN.items():
        if name.startswith("Squares."):
            text = obj.with_suffix(".lean.log").read_text()
            for line in text.splitlines():
                if ("depends on axioms" in line or "does not depend on" in line
                        or "warning:" in line or "error:" in line):
                    print(line.replace(str(HERE) + "/", ""))
    print(f"{len(SEEN)} verified ({sum(x.startswith(UPSTREAM) for x in SEEN)} DPRM), "
          f"{len(CHECKED)} replayed, {len(SEEN) - len(CHECKED)} current")


if __name__ == "__main__":
    main()
