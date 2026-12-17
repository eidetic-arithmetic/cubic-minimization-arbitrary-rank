#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
lake env lean verification/RankThreeCheck.lean
lake env lean verification/RankFourCheck.lean
lake env lean --run verification/Replay.lean
