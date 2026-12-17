import CubicInteriorShortSlice
import CubicShortSliceCells
import CubicCellComposition
namespace CubicInteriorCellDescent
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction CubicRawRegularThreshold CubicOccupiedSlab CubicRawWitnessBudget
open CubicIntegerJets CubicIntegralChart CubicExactCriticalChart CubicPenaltyLimit CubicCriticalQuartic CubicInteriorShortSlice
variable {n k : ℕ}

def Interior (g : Input k) := Irreducible (CubicSingularJoins.leading (objective g) : MvPolynomial (Fin k) ℂ) ∧
  ∃ (j : Fin k) (d : CubicDeformedBox.V k),d∈locus (test g j) ∧ ∀ i,0<d i

def localWidth (S : ℕ) := CubicShortSliceCells.width (sliceBits S)

theorem local_step (g : Input k) (four : k=4) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (ex : Exceptional g (CubicShortConeDirection.multiplier*(S+1))) (mode : Interior g)
    (x : Point k) (nn : TernarySlices.nonneg x) :
    ∃ (b : Cell k) (u : Fin b.rays.length → ℕ),b.rays.length≤3 ∧ TernarySlices.nonneg b.anchor ∧
      (∀ v∈b.rays,TernarySlices.nonneg v) ∧ (∀ i,|b.anchor i|≤(2:ℤ)^localWidth S) ∧
      (∀ w∈b.rays,∀ i,|w i|≤(2:ℤ)^localWidth S) ∧ TernarySlices.nonneg (param b.anchor b.rays u) ∧
      evaluate (objective g) (param b.anchor b.rays u)≤evaluate (objective g) x := by
  subst k
  obtain ⟨irr,j,d,hd,pos⟩ := mode
  obtain ⟨a,h,y,nz,size,bound,_,ok,cost⟩ := slice g j S m ex irr d hd pos x nn
  have sz (i) := (size i).trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (by unfold sliceBits; omega : rowBits S≤sliceBits S))
  obtain ⟨b,⟨u,eq⟩,count,anc,dir,ab,rb⟩ := CubicShortSliceCells.extract a h _ le_rfl nz sz bound y ok
  have yn := (TernarySlices.orthant_spec _).mp ((TernarySlices.slab_spec ..).mp ok).2
  exact ⟨b,u,by omega,anc,dir,ab,rb,eq ▸ yn,eq ▸ cost⟩

def width (L W : ℕ) := W+localWidth (sizeBound L W+1)+3

theorem linear (L W : ℕ) : width L W≤(100*sliceBits 1+100)*(L+W+10) := by
  have h := CubicInteriorShortSlice.linear (sizeBound L W+1)
  have e : sizeBound L W+1+1≤3*(L+W+10) := by unfold sizeBound; omega
  have p := h.trans (Nat.mul_le_mul_left (sliceBits 1) e)
  unfold width localWidth CubicShortSliceCells.width
  nlinarith only [p,show W≤L+W+10 by omega,Nat.zero_le ((sliceBits 1)*(L+W+10))]

theorem cell (A : List (RationalProjection.Inequality n)) (f : Objective n) (t : ℚ) (c : Cell n)
    (four : c.rays.length=4) (W : ℕ) (fit : Fits A c W) (w : Fin c.rays.length → ℕ)
    (hit : evaluate f (param c.anchor c.rays w)≤t)
    (ex : Exceptional (chart c f t) (CubicShortConeDirection.multiplier*(sizeBound (inputBits A f t) W+2)))
    (mode : Interior (chart c f t)) : ∃ (b : Cell n) (v : Fin b.rays.length → ℕ),b.rays.length≤3 ∧
      Fits A b (width (inputBits A f t) W) ∧ evaluate f (param b.anchor b.rays v)≤t := by
  let S := sizeBound (inputBits A f t) W+1
  let g := chart c f t
  have m := mass_bits A f t c W (by omega) fit.2.2.1 fit.2.2.2
  have size : CubicPolarChart.mass g≤(2:ℤ)^S := by
    rw [(CubicRawBoundedThreshold.parts g 0).2,pow_succ]; linarith only [m.1,m.2]
  obtain ⟨b,u,count,anc,dir,ab,rb,nn,le⟩ := local_step g four S size ex mode (intPoint w) (fun i => Int.natCast_nonneg _)
  obtain ⟨v,eq⟩ := CubicCellComposition.param_eq c b u
  let y := param b.anchor b.rays u
  let k := fun i => (y i).toNat
  have e : intPoint k=y := funext fun i => Int.toNat_of_nonneg (nn i)
  have yh : evaluate f (param c.anchor c.rays k)≤t := by apply (cell_hit c f t k).mp; rw [e]; exact le.trans ((cell_hit c f t w).mpr hit)
  refine ⟨CubicCellComposition.image c b,v,by simpa [CubicCellComposition.image] using count,
    CubicCellComposition.fits A c W fit (by omega) b _ anc dir ab rb,?_⟩
  rwa [CubicCellComposition.formula,e,←eq] at yh
end CubicInteriorCellDescent
