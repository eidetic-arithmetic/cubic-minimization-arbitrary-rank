#!/usr/bin/env python3
"""Verify the public edition and optional replay subset; never write to source files."""
from __future__ import annotations
import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
CURVED = HERE / "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved"
EDITION = HERE / "One-or-Two-Squares.pdf"
SOURCE = CURVED / "One-or-Two-Squares.tex"
REFERENCE = HERE / "REPLAY-EDITION-2026-12-28.txt"
DIGESTS = {
    "One-or-Two-Squares.pdf": "1bd4710324f12a3bc3796212c5e5effa76e6a135300d770d09b9295b0b2ba4f3",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/One-or-Two-Squares.tex": "9a7fbe503b3fb6e2ef077017c1408ed4a405fe1eb5632b46e9b5405950175a2d",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/one-square.md": "97f01bda5156cbf3ba47ba4e9f742d0b8abbd5ebeeb527256155ec5c1743f9c9",
    "source/papers/10-Signed-Cubic-Equations/gram/two-guard.md": "aa5e56712ab127dea141a27f3eb527cc704ef8be8c6997e3ab5eee281d010590",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/square-boundary-audit.md": "f3c6a36a3fba652002310006a5ef27d0a3910344630bfa4eea9e588bfe1002c2",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_one_square.py": "69ad6c5b4aa9b522ac58d431afc79921e5cb0cd64ac26d905b6fe3fb7376f6a9",
    "source/papers/10-Signed-Cubic-Equations/gram/check_two_guard.py": "a359f12385b2bd070d0d5c4ca213d7304e1d671bef9cd9abf747d63a660e46ef",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_square_boundary.py": "7432335c6d86ed4abd9107f70176cd6f9229e6bb42e518e96250008c1eb9346d",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_small_certificates.py": "4446fc6ea9987de830312338c67cb7aa9878a354314f1ba7bc019ed458030030",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_two_free.py": "385e34ee1a42121ebfcbb33a0bd2ca90f4685faec17b843ce84c63da314c26ce",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_one_free_hard.py": "93907cdb6e5ec4467bd51f53f96db3116a1f9addfcbbc977a05282eba20fba7d",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_one_free_section.py": "e51ec63d30d79a75f832e8a3a3a5594d24a6f183e17dbebb59abdf989265f2b5",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_zero_cost.py": "fd51780c0f851768bbb7b2f06eb70ca536635bf7ba09a5a7d3a159ca335f7588",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_binary_base.py": "51070647901971eebfd96377f8e0c9be287e0d000ab576640ed82b268c54fd1c",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_scalar_image.py": "c87471e1c0b6f9abe685037811b8256300c59ef79ae1763d2aa7189b56386f0d",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_constant_directions.py": "961728981e0a716a30b13324df807c3f8230e82289f0e54a23e0f6d35ff8a772",
    "source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_moving_directions.py": "6aff6f930443a74628c2a90f0996fed35a01b97191af7e15fe9eef4289615615",
    "REPLAY-EDITION-2026-12-28.txt": "9a8c19e1b6b37e26e44724ae835f041fb2156978c1c34b537db57554f93f361f"
}
CHECKS = ("check_one_square.py", "../../../10-Signed-Cubic-Equations/gram/check_two_guard.py", "check_square_boundary.py", "check_small_certificates.py", "check_two_free.py", "check_one_free_hard.py", "check_one_free_section.py", "check_zero_cost.py", "check_binary_base.py", "check_scalar_image.py", "check_constant_directions.py", "check_moving_directions.py",)
LAYOUT_SHA256 = "57021f1343e66614ede69241e11229ca0a59166a6a3f6dda322644e03ec85af9"

def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def verify_hashes() -> None:
    for name, expected in DIGESTS.items():
        if sha((HERE / name).read_bytes()) != expected:
            raise SystemExit(f"Public file changed: {name}")
    print(f"{len(DIGESTS)} public edition SHA-256 matches.")

def rebuild() -> None:
    with tempfile.TemporaryDirectory(prefix="square-edition-") as w:
        subprocess.run(["latexmk", "-pdf", "-halt-on-error", "-interaction=nonstopmode",
                        str(SOURCE)], cwd=w, check=True)
        def extract(path: Path) -> bytes:
            return subprocess.check_output(["pdftotext", "-layout", str(path), "-"])
        original = extract(EDITION)
        rebuilt = extract(Path(w) / EDITION.name)
        if original != rebuilt or sha(original) != LAYOUT_SHA256:
            raise SystemExit("Layout text differs from historical replay. Compare toolchain versions.")
        print("Rebuilt and original layout text match the historical SHA-256:", LAYOUT_SHA256)

def replay() -> None:
    if not __debug__:
        raise SystemExit("Run without Python optimization, since these checks use assert.")
    chunks = []
    for filename in CHECKS:
        print(filename, flush=True)
        output = subprocess.check_output([sys.executable, "-E", "-B", filename], cwd=CURVED)
        chunks.append(f"== {filename}\n".encode("ascii") + output)
    if b"".join(chunks) != REFERENCE.read_bytes():
        raise SystemExit("Replay output differs from the recorded public excerpt.")
    print(f"{len(CHECKS)} public-script transcripts agree.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="rebuild TeX and compare layout text")
    parser.add_argument("--replay", action="store_true", help="rerun the 12 public finite checks")
    args = parser.parse_args()
    verify_hashes()
    if args.rebuild:
        rebuild()
    if args.replay:
        replay()
