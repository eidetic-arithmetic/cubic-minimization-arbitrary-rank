import CubicCoupledFacetWidth
import Lean.Util.CollectAxioms

/- This file checks only the cost-invariant strengthening and its existing
   interface. It does not assert the full compact-optimizer theorem. -/

#print axioms CubicCoupledFacetWidth.minimum_transfer
#print axioms CubicCoupledFacetWidth.above_cost

open Lean Elab Command in
run_cmd do
  let declarations : Array Name := #[
    `CubicCoupledFacetWidth.minimum_transfer,
    `CubicCoupledFacetWidth.above_cost,
    `CubicCoupledFacetWidth.above,
    `CubicCoupledFacetWidth.slice]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for decl in declarations do
    unless (env.find? decl).any (fun c => c matches .thmInfo _) do
      throwError "Missing theorem: {decl}"
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
    logInfo m!"{decl}: {axioms}"
