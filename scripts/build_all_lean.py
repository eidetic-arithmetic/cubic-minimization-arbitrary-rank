#!/usr/bin/env python3
"""Resumable cached build + transitive leanchecker replay + axiom audit for Paper 15."""
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = ROOT.parents[1]
LEAN_DIR = ROOT / "Lean"
ARB_DIR = LEAN_DIR / "ArbitraryRank"
OUT_DIR = LEAN_DIR / ".build"
OUT_DIR.mkdir(parents=True, exist_ok=True)
TOOLS_LEAN = REPO_ROOT / "tools/lean"


def main():
    base_lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=TOOLS_LEAN, text=True
    ).strip()
    lean_bin = subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=TOOLS_LEAN, text=True
    ).strip()
    lc_bin = subprocess.check_output(
        ["lake", "env", "which", "leanchecker"], cwd=TOOLS_LEAN, text=True
    ).strip()
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{OUT_DIR}:{base_lean_path}"

    mods = {}
    for p in ARB_DIR.glob("*.lean"):
        mods[p.stem] = (p, ARB_DIR)
    mods["CubicMinimizationAllRank"] = (LEAN_DIR / "CubicMinimizationAllRank.lean", LEAN_DIR)
    mods["CubicPaper15Bridge"] = (LEAN_DIR / "CubicPaper15Bridge.lean", LEAN_DIR)

    deps = {}
    for m, (p, _) in mods.items():
        txt = p.read_text(encoding="utf-8")
        imps = [
            imp
            for imp in re.findall(r"^(?:public )?import (?:all )?([\w.]+)", txt, re.M)
            if imp in mods
        ]
        deps[m] = set(imps)

    def needs_build(m):
        src, _ = mods[m]
        olean = OUT_DIR / f"{m}.olean"
        if not olean.exists():
            return True
        mt = olean.stat().st_mtime
        if src.stat().st_mtime > mt:
            return True
        for d in deps[m]:
            do = OUT_DIR / f"{d}.olean"
            if not do.exists() or do.stat().st_mtime > mt:
                return True
        return False

    def build_one(m):
        if not needs_build(m):
            return (m, "cached", "")
        src, rdir = mods[m]
        tmp = OUT_DIR / f"{m}.olean.tmp"
        olean = OUT_DIR / f"{m}.olean"
        r1 = subprocess.run(
            [lean_bin, "-R", str(rdir), "-o", str(tmp), str(src)],
            env=env,
            capture_output=True,
            text=True,
        )
        if r1.returncode != 0:
            return (m, "lean_fail", r1.stdout + r1.stderr)
        os.replace(tmp, olean)
        return (m, "built", r1.stdout + r1.stderr)

    completed = set()
    in_progress = set()
    failed = []
    total = len(mods)
    built_cnt = 0
    cached_cnt = 0

    with ThreadPoolExecutor(max_workers=3) as ex:
        futures = {}
        while len(completed) < total and not failed:
            ready = [
                m
                for m in mods
                if m not in completed and m not in in_progress and deps[m].issubset(completed)
            ]
            for m in ready:
                if len(futures) >= 3:
                    break
                in_progress.add(m)
                futures[ex.submit(build_one, m)] = m
            if not futures:
                break
            done_f = next(as_completed(futures))
            m = futures.pop(done_f)
            mod_name, status, out = done_f.result()
            if status in ("built", "cached"):
                completed.add(mod_name)
                if status == "built":
                    built_cnt += 1
                else:
                    cached_cnt += 1
                if (built_cnt + cached_cnt) % 20 == 0 or mod_name in (
                    "CubicSchanuel",
                    "CubicPaper15Bridge",
                ):
                    print(
                        f"[{len(completed)}/{total}] {mod_name}: {status} (built={built_cnt}, cached={cached_cnt})",
                        flush=True,
                    )
            else:
                failed.append((mod_name, status, out))
                print(f"FAILED {mod_name} ({status}):\n{out}", file=sys.stderr, flush=True)
                break

    if failed:
        sys.exit(1)

    print("Running full transitive leanchecker on CubicPaper15Bridge...", flush=True)
    r_lc = subprocess.run([lc_bin, "CubicPaper15Bridge"], env=env, capture_output=True, text=True)
    if r_lc.returncode != 0:
        print("leanchecker FAILED:\n" + r_lc.stdout + r_lc.stderr, file=sys.stderr)
        sys.exit(1)
    (OUT_DIR / "CubicPaper15Bridge.verified").touch()

    print("Running Audit.lean and check_axioms.py...", flush=True)
    r_aud = subprocess.run(
        [lean_bin, str(LEAN_DIR / "Audit.lean")], env=env, capture_output=True, text=True
    )
    if r_aud.returncode != 0:
        print("Audit.lean FAILED:\n" + r_aud.stdout + r_aud.stderr, file=sys.stderr)
        sys.exit(1)
    (LEAN_DIR / "AXIOM-AUDIT.txt").write_text(r_aud.stdout, encoding="utf-8")
    r_chk = subprocess.run(
        ["python3", str(ROOT / "scripts/check_axioms.py"), str(LEAN_DIR / "AXIOM-AUDIT.txt")],
        capture_output=True,
        text=True,
    )
    print(r_chk.stdout, end="")
    if r_chk.returncode != 0:
        print(r_chk.stderr, file=sys.stderr)
        sys.exit(1)
    print(f"ALL {total} MODULES BUILT, LEANCHECKER-REPLAYED, AND AXIOM-AUDITED!")


if __name__ == "__main__":
    main()
