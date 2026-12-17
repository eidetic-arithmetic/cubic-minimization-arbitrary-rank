import Lean.Replay
import Lean.Util.Path
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let lines (p : String) := do
    pure (((← IO.FS.readFile p).splitOn "\n").map String.trim
      |>.filter (· ≠ "") |>.toArray)
  let mods := (← lines "verification/replay-order.txt").map String.toName
  let deps := (← lines "verification/replay-deps.txt").map fun s => ({module := s.toName} : Import)
  let base ← importModules deps {}
  let mut known : NameSet := {}
  for mod in base.allImportedModuleNames do
    if mods.contains mod then throw (IO.userError s!"Unexpected project import: {mod}")
    known := known.insert mod
  let mut checked := base
  let mut count := 0
  let mut entries := 0
  for mod in mods do
    let (data, _) ← readModuleData (← findOLean mod)
    for dep in data.imports do
      unless known.contains dep.module do throw (IO.userError s!"Missing dependency {dep.module} in {mod}")
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if let some prev := checked.toKernelEnv.find? c.name then
        match prev, c with
        | .thmInfo a, .thmInfo b =>
          unless a.name == b.name && a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
            throw (IO.userError s!"Conflicting repeated theorem {c.name}")
        | _, _ => throw (IO.userError s!"Repeated non-theorem {c.name}")
      else
        constants := constants.insert c.name c
    checked := Environment.ofKernelEnv (← Environment.replay constants (checked.setMainModule mod)).toKernelEnv
    known := known.insert mod
    count := count + 1
    entries := entries + constants.size
    if count % 40 == 0 then
      IO.println s!"Replayed {count}/{mods.size} modules"
      (← IO.getStdout).flush
  for n in [`RankThreePaper.exactMinimum, `RankThreePaper.strictPositivity,
      `RankThreePaper.checkedAnswer, `EndToEndManuscriptVerification.solveFromCoeffs_correct,
      `EndToEndManuscriptVerification.strictlyPositiveFromCoeffs_correct,
      `CubicRankFourOptimizer.solveRankFour_correct, `RankFourPaper.optimizer_correct,
      `RankFourPaper.threshold_correct, `RankFourPaper.strictlyPositive_correct,
      `RankFourPaper.threshold_certificates, `RankFourPaper.threshold_padding,
      `CubicRankFourThreshold.rankFour_threshold_in_NP,
      `CubicRankFourThreshold.rankFour_threshold_NP_complete] do
    unless (checked.toKernelEnv.find? n).any (fun c => c matches .thmInfo _) do throw (IO.userError s!"Missing theorem {n}")
    IO.println s!"Kernel replay accepted: {n}"
  IO.println s!"Replayed {count} project modules with {entries} constants"
