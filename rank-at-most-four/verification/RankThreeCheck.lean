import RankThreePaper
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let claims := [`RankThreePaper.exactMinimum, `RankThreePaper.strictPositivity,
    `RankThreePaper.checkedAnswer, `RankThreeMinimum.checkedSolve_sound,
    `CubicPolyhedra.encoding_complete, `CubicPolyhedra.encoding_sound,
    `CubicPolyhedra.polynomial_semantics, `IntegerMonoidCover.cover_correct,
    `BinaryCubicOptimizer.solve_correct, `RationalPolynomialMesh.separate,
    `RationalPolynomialMesh.sample, `TernaryLeadingDecision.test_correct,
    `TernaryCriticalTail.regular_tail, `TernaryCriticalTail.exists_certificate,
    `TernaryPlaneClassification.dependent_witness, `TernaryRationalCones.cone_witness,
    `TernaryRadicalOptimizer.terminates, `TernaryCriticalTail.fiber_correct,
    `TernaryConjugateAxes.from_critical_direction, `CubicCriticalSignature.nonreal,
    `CubicTraceLattice.realize, `CubicTraceGeometry.presentation,
    `CubicFieldQuadraticJet.translation_iff, `TernaryNormOptimizer.terminates,
    `TranslatedCubicNorm.unitPoint_spec, `TernaryExhaustion.terminates,
    `TernaryExhaustion.run_correct, `RankThreePaper.exampleValue,
    `RankThreePaper.exampleDiagonal]
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for decl in claims do
    unless env.contains decl do
      throwError "missing declaration {decl}"
  let (_, result) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless permitted.contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axiom dependencies."

#guard ([0, (1/2 : ℚ), 1] : List ℚ).map
  (fun r => (TernaryLeadingDecision.formula RankThreePaper.exampleForm).eval r) ==
  [true, false, true]

#guard (match RankThreeMinimum.ternary RankThreePaper.exampleForm with
  | .unbounded => true
  | _ => false)
