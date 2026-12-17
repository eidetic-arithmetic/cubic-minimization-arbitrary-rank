import CubicTernaryBinaryBridge
namespace CubicTernaryCellWitness
open CubicPolyhedra RationalProjection OneRecessionDirection CubicRawWitnessBudget CubicIntegerJets
open CubicSignedNormThreshold CubicSignedBinaryThreshold CubicBinaryNormSlice CubicOccupiedSlab
open CubicEssentialContact CubicRawRegularThreshold CubicRawRayWitness CubicOrthantReduction
open CubicCellComposition CubicIntegralChart IntegerMonoidCover CubicTernaryPacketFields CubicCertificateLattice
open scoped Matrix
variable {n : ℕ}

def parameter (L W : ℕ) := CubicTernaryBinaryBridge.budget L (CubicDerivedTernaryChart.width (sizeBound L W+1)) W
def witnessWidth (n L W : ℕ) := CubicSignedNormThreshold.chartWidth n L (parameter L W)

theorem pull (c : Cell n) (f : Objective n) (t : ℚ) (x : Point c.rays.length) :
    (evalZ (chart c f t) x:ℚ)=(t.den:ℚ)*CubicClearInput.denom f*evaluate f (CubicEssentialForms.image c x)-
      (CubicClearInput.denom f:ℚ)*t.num := by
  rw [correct_eval,show objective (chart c f t)=_ from represent c _,CubicEssentialForms.pullback_int,CubicClearInput.evaluate_clear]
  have v : evaluate (shifted f t) (CubicEssentialForms.image c x)= -t+evaluate f (CubicEssentialForms.image c x) := by
    change -t*1+_= _; rw [mul_one]; rfl
  rw [v,show CubicClearInput.denom (shifted f t)=t.den*CubicClearInput.denom f by simp [shifted,CubicClearInput.denom]]
  have dt : (t.den:ℚ)*t=t.num := by
    rw [mul_comm]; exact ((div_eq_iff (by exact_mod_cast t.den_nz : (t.den:ℚ)≠0)).mp t.num_div_den).symm
  push_cast; linear_combination -(CubicClearInput.denom f:ℚ)*dt

private theorem by_dim {k : ℕ} (eq : k=3) (P : List (Inequality n)) (f : Objective n) (t : ℚ)
    (rank4 : rank P≤4) (p : Point n) (B : Matrix (Fin n) (Fin k) ℤ) (g : Input k) (W : ℕ)
    (ps : ∀ i,small (p i) W) (bs : ∀ i j,small (B i j) W)
    (anc : inPoly P (rational p)) (rays : ∀ j,inRec P (rational (B.transpose j)))
    (mp : ∀ y : Point k,(evalZ g y:ℚ)=(t.den:ℚ)*CubicClearInput.denom f*evaluate f (p+B.mulVec y)-
      (CubicClearInput.denom f:ℚ)*t.num)
    (y : Point k) (yn : ∀ i,0≤y i) (fe : inPoly P (rational (p+B.mulVec y))) (hit : evaluate f (p+B.mulVec y)≤t)
    (bound : CubicPolarChart.mass g≤(2:ℤ)^(sizeBound (inputBits P f t) W+1))
    (core : Core g (sizeBound (inputBits P f t) W+1)) :
    let L := inputBits P f t
    let U := witnessWidth n L W
    PointPass P f t U ∨ BinaryPass P f t (pureWidth n L (U+4)) := by
  subst k
  obtain ⟨M⟩ := CubicDerivedTernaryChart.derived g _ bound core
  exact CubicTernaryBinaryBridge.from_model P f t rank4 p B g W _ M ps bs anc rays mp ⟨y,yn,fe,hit⟩

theorem cell (P : List (Inequality n)) (f : Objective n) (t : ℚ) (rank4 : rank P≤4)
    (c : Cell n) (W : ℕ) (fit : Fits P c W) (eq : c.rays.length=3)
    (core : Core (chart c f t) (sizeBound (inputBits P f t) W+1))
    (w : Fin c.rays.length → ℕ) (hit : evaluate f (param c.anchor c.rays w)≤t) :
    let L := inputBits P f t
    let U := witnessWidth n L W
    PointPass P f t U ∨ BinaryPass P f t (pureWidth n L (U+4)) := by
  let B : Matrix (Fin n) (Fin c.rays.length) ℤ := fun i j => c.rays.get j i
  have e (y : Point c.rays.length) : c.anchor+B.mulVec y=CubicEssentialForms.image c y := by
    ext i; simp [Matrix.mulVec,dotProduct,B,CubicEssentialForms.image,mul_comm]
  have z : c.anchor+B.mulVec (intPoint w)=param c.anchor c.rays w := by
    rw [e,CubicCellComposition.formula]; rfl
  have rank : c.rays.length≤4 := by omega
  have m := mass_bits P f t c W rank fit.2.2.1 fit.2.2.2
  apply by_dim eq P f t rank4 c.anchor B (chart c f t) W fit.2.2.1 (fun i j => fit.2.2.2 j i)
    fit.1 (fun j => fit.2.1 _ (List.get_mem _ j)) (fun x => by rw [e]; exact pull c f t x) (intPoint w)
    (fun _ => Int.natCast_nonneg _) (z ▸ CubicCellBitBounds.chart_feasible P c fit.1 fit.2.1 w) (z ▸ hit) _ core
  rw [(CubicRawBoundedThreshold.parts _ 0).2,pow_succ]; linarith only [m.1,m.2]
end CubicTernaryCellWitness
