#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  printf 'Usage: %s /path/to/cubic-minimization-arbitrary-rank\n' "$0" >&2
  exit 2
fi

here="$(cd -- "$(dirname -- "$0")" && pwd)"
public="$(cd -- "$1" && pwd)"
repo="$(git -C "$here" rev-parse --show-toplevel)"
shared="$repo/tools/lean"
out="$here/.build"
mkdir -p "$out"

# One writer per persistent cache. Keep the shared Mathlib build read-only here.
exec 9>"$out/.lock"
flock 9
cd "$shared"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"

build() {
  local root="$1" module="$2"
  shift 2
  local module_path="${module//.//}" source object stamp rebuild dep staged
  source="$root/$module_path.lean"
  object="$out/$module_path.olean"
  stamp="$out/$module_path.verified"
  rebuild=false

  [[ -r "$source" ]] || { printf 'Missing Lean source %s\n' "$source" >&2; exit 1; }
  if [[ ! -f "$object" || "$source" -nt "$object" ||
        "$shared/lean-toolchain" -nt "$object" || "$shared/lake-manifest.json" -nt "$object" ]]; then
    rebuild=true
  fi
  for dep in "$@"; do
    if [[ "$out/${dep//.//}.olean" -nt "$object" ]]; then
      rebuild=true
    fi
  done
  if "$rebuild"; then
    mkdir -p "$(dirname -- "$object")"
    staged="$object.tmp"
    lean -DautoImplicit=false -R "$root" -o "$staged" "$source"
    mv -f -- "$staged" "$object"
    rm -f -- "$stamp"
  fi
  if [[ ! -f "$stamp" || "$object" -nt "$stamp" ]]; then
    leanchecker -v "$module"
    touch "$stamp"
  fi
}

explicit="$public/Lean/ArbitraryRank"
companion="$public/beyond-minimization/Lean"
grid="$repo/ops/repo-map-2026-12/literature-and-priority"
build "$explicit" CubicExplicitStatement
build "$explicit" CubicExplicitHeights CubicExplicitStatement
build "$companion" CubicArithmeticBeyondMinimization.ExternalHypotheses
build "$companion" CubicArithmeticBeyondMinimization.Part3_SubspaceTubes CubicArithmeticBeyondMinimization.ExternalHypotheses
build "$grid" GridTube CubicArithmeticBeyondMinimization.Part3_SubspaceTubes
build "$here" GridRowTrace CubicExplicitHeights
build "$here" GridRowNorm GridRowTrace
build "$here" GridRowSubspace GridRowTrace
build "$here" GridRowFrames GridRowSubspace
build "$here" GridRowBudget GridRowFrames
build "$here" GridRowFormHeight GridRowFrames
build "$here" GridRowCover GridRowFormHeight GridTube
build "$here" GridRowTheorem GridRowCover GridRowBudget
