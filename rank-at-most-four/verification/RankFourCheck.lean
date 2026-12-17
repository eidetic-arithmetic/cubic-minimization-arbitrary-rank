import RankFourPaper
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let declarations : Array Name := #[
    `EndToEndManuscriptVerification.solveFromCoeffs_correct,
    `EndToEndManuscriptVerification.strictlyPositiveFromCoeffs_correct,
    `RankFourPaper.optimizer_correct, `RankFourPaper.threshold_correct,
    `RankFourPaper.strictlyPositive_correct, `RankFourPaper.threshold_certificates,
    `CubicRankFourOptimizer.solveRankFour_correct,
    `CubicRankFourThreshold.rankFour_threshold_in_NP,
    `CubicRankFourThreshold.rankFour_threshold_NP_complete,
    `RankFourPaper.threshold_padding, `RankFourPaper.Example.norm_step,
    `RankFourPaper.Example.orbit_spec, `RankFourPaper.Example.slice_one]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for decl in declarations do
    unless (env.find? decl).any (fun c => c matches .thmInfo _) do
      throwError "Missing theorem: {decl}"
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do throwError "{decl} uses unexpected axiom {ax}"
    logInfo m!"{decl}: {axioms}"
