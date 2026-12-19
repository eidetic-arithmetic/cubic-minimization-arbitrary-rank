# Rank-five cubic minimization: Lean source and audit

[Paper (PDF)](Deciding-Cubic-Integer-Minimization-in-Recession-Rank-Five.pdf) · [LaTeX](Deciding-Cubic-Integer-Minimization-in-Recession-Rank-Five.tex) · [Download the Lean source workspace](Canonical-Cubic-Lean-Workspace.zip) · [SHA-256](SHA256SUMS)

This is the archived Lean 4.19.0 workspace for the unconditional exact optimizer through recession rank five, in arbitrary ambient dimension. It is separate from this repository's Lean 4.36.0 arbitrary-rank project. The archive contains 706 project Lean modules, the audit driver, pinned dependencies, and the original third-party attribution and license notices. Its Lean and build files are byte-for-byte copies of the archived sources.

## What the audit covered

- `CubicFiveFuelSearch.solveRankFive_halts_unconditional`: the optimizer terminates on the stated rational input with degree at most three and recession rank at most five.
- `CubicFiveFuelSearch.solveRankFive_correct_unconditional`: its result certifies an empty feasible lattice set, unboundedness below, or a minimum with an attaining integer vector.
- `CubicFiveBakerLower.principalLower`: the logarithm bound used by the optimizer is proved in the workspace rather than supplied as an extra premise.

The archived Lean build and transitive audit reported 12,812 declarations across the 706 modules, with only `propext`, `Classical.choice`, and `Quot.sound`. This publication rechecked source hashes and archive integrity, not a fresh Lean build. The complexity bounds discussed in [Arithmetic Budgets](Rank-Five-Arithmetic-Budgets.md) are separate mathematical arguments; the archived optimizer audit does not certify those bit-complexity bounds.

## Reproduce

Verify `sha256sum -c SHA256SUMS` in this directory, then unzip the source package and enter `Canonical-Cubic-Lean-Workspace/`. With Git and [elan](https://github.com/leanprover/elan) installed, run:

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean CanonicalAudit.lean
```

The Lake manifest pins Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archive retains the Baker port's Apache-2.0 and HOL Light notices alongside the repository's MIT license.
