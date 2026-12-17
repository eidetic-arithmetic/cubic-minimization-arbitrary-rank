import CubicBinaryThresholdBudget
namespace CubicBinaryThresholdBudget
open CubicPolyhedra CubicRawWitnessBudget CubicRawNormResidual CubicSignedNormThreshold
open CubicNormChainPacket CubicBinaryNormSlice CubicNormChainBudget CubicRationalBitChecks CubicBitThreshold
open CubicBalancedGenerators CubicShortCertificates

def PolynomialBudget (f : ℕ → ℕ) := ∃ p : Polynomial ℕ,∀ x,p.eval x=f x

private theorem constant (c : ℕ) : PolynomialBudget (fun _ => c) := ⟨Polynomial.C c,by simp⟩
private theorem variable' : PolynomialBudget id := ⟨Polynomial.X,by simp⟩
private theorem plus {f g : ℕ → ℕ} (a : PolynomialBudget f) (b : PolynomialBudget g) :
    PolynomialBudget (fun x => f x+g x) := by obtain ⟨p,h⟩ := a; obtain ⟨q,j⟩ := b; exact ⟨p+q,by simp [h,j]⟩
private theorem times {f g : ℕ → ℕ} (a : PolynomialBudget f) (b : PolynomialBudget g) :
    PolynomialBudget (fun x => f x*g x) := by obtain ⟨p,h⟩ := a; obtain ⟨q,j⟩ := b; exact ⟨p*q,by simp [h,j]⟩
private theorem power {f : ℕ → ℕ} (a : PolynomialBudget f) (k : ℕ) :
    PolynomialBudget (fun x => (f x)^k) := by obtain ⟨p,h⟩ := a; exact ⟨p^k,by simp [h]⟩

open Lean Meta Elab Tactic in
private partial def reflectBudget (x e : Expr) : TacticM Expr := do
  let e := e.headBeta
  if e == x then return mkConst ``variable'
  unless e.containsFVar x.fvarId! do return ← mkAppM ``constant #[e]
  if let .letE _ _ v b _ := e then return ← reflectBudget x (b.instantiate1 v)
  let args := e.getAppArgs
  let name := e.getAppFn.constName?
  if name == some ``HAdd.hAdd || name == some ``HMul.hMul then
    let l ← reflectBudget x args[args.size-2]!
    let r ← reflectBudget x args[args.size-1]!
    return ← mkAppM (if name == some ``HAdd.hAdd then ``plus else ``times) #[l,r]
  if name == some ``HPow.hPow then
    let p ← reflectBudget x args[args.size-2]!
    return ← mkAppM ``power #[p,args[args.size-1]!]
  let target := mkApp (mkConst ``PolynomialBudget) (← mkLambdaFVars #[x] e)
  for decl in ← getLCtx do
    if decl.type.isAppOf ``PolynomialBudget then
      if ← withTransparency .reducible (isDefEq decl.type target) then return decl.toExpr
  throwError "unrecognized budget term {e}"

open Lean Meta Elab Tactic in
elab "poly_budget" : tactic => withMainContext do
  let g ← getMainGoal
  let fn := (← g.getType).appArg!
  let p ← withLocalDeclD `x (mkConst ``Nat) fun x => reflectBudget x (mkApp fn x)
  g.assign p
  replaceMainGoal []

set_option maxHeartbeats 2500000 in
theorem polynomial : PolynomialBudget storage ∧ PolynomialBudget work := by
  have C : PolynomialBudget cellCap := by unfold cellCap; poly_budget
  have S : PolynomialBudget (fun L => CubicTernaryCellWitness.parameter L (cellCap L)) := by
    unfold CubicTernaryCellWitness.parameter CubicTernaryBinaryBridge.budget CubicDerivedTernaryChart.width
      CubicTernaryPacketFields.width CubicDerivedTernaryChart.parameterBits CubicDerivedTernaryChart.entryBits
      CubicDerivedTernaryChart.embeddingBits CubicTernaryResidualPresentation.orderBits
      CubicTernaryResidualPresentation.shiftBits CubicTernaryShortTranslation.bits
      CubicPinnedQuartics.denBits CubicTernaryAffineNorm.affineBits CubicRawRegularThreshold.sizeBound
    dsimp only; poly_budget
  have U : PolynomialBudget (fun L => CubicTernaryCellWitness.witnessWidth (L+4) L (cellCap L)) := by
    unfold CubicTernaryCellWitness.witnessWidth chartWidth CubicSliceRowBits.sliceWidth CubicSliceRowBits.nextWidth
    poly_budget
  have P : PolynomialBudget packetCap := by unfold packetCap pureWidth CubicSliceRowBits.sliceWidth CubicSliceRowBits.nextWidth; poly_budget
  have W : PolynomialBudget width := by unfold width pointWidth; poly_budget
  constructor
  · change PolynomialBudget (fun x => storage x)
    dsimp only [storage,outerBits,CubicNormChainBudget.witnessBits,B,fieldWidth,transportWidth,CubicBalancedGenerators.width,steps]; poly_budget
  · change PolynomialBudget (fun x => work x)
    dsimp only [work,localBudget,gateBound,headerCost,CubicSampleGates.sampleBudget,CubicFacetGates.rowBudget,
      CubicFacetGates.nodeBudget,gateBudget,words,budget,B,fieldWidth,transportWidth,CubicBalancedGenerators.width,steps]; poly_budget
end CubicBinaryThresholdBudget
