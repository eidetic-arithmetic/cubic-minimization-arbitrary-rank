import CubicCellComposition
import CubicShortSliceCells
import CubicRawTwoRayThreshold
namespace CubicLevelCellDescent
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection CubicIntegerJets
open CubicOccupiedSlab CubicRawRegularThreshold CubicRawWitnessBudget TernarySlices
variable {n : ℕ}

theorem lift (A : List (Inequality n)) (f : Objective n) (t : ℚ) (c : Cell n) (r : c.rays.length≤4)
    (W : ℕ) (fit : Fits A c W) (w : Fin c.rays.length → ℕ) (hit : evaluate f (param c.anchor c.rays w)≤t)
    (B : ℕ) (a : Point c.rays.length) (h : ℤ) (y : Point c.rays.length) (nz : a≠0)
    (ab : ∀ i,|a i|≤(2:ℤ)^B) (hb : |h|≤(2:ℤ)^B)
    (py : inPoly (slab (rational a) h h (orthant _)) (rational y))
    (cost : evaluate (objective (chart c f t)) y≤evaluate (objective (chart c f t)) (intPoint w)) :
    ∃ (b : Cell n) (v : Fin b.rays.length → ℕ), b.rays.length<c.rays.length ∧
      Fits A b (W+CubicShortSliceCells.width B+3) ∧ evaluate f (param b.anchor b.rays v)≤t := by
  obtain ⟨b,⟨u,eq⟩,count,anc,dir,bs,ds⟩ := CubicShortSliceCells.extract a h B r nz ab hb y py
  obtain ⟨v,ev⟩ := CubicCellComposition.param_eq c b u
  have yn := (orthant_spec _).mp ((slab_spec ..).mp py).2
  let k := fun i => (y i).toNat
  have e : intPoint k=y := funext fun i => Int.toNat_of_nonneg (yn i)
  have yh : evaluate f (param c.anchor c.rays k)≤t := by
    apply (cell_hit c f t k).mp; rw [e]; exact cost.trans ((cell_hit c f t w).mpr hit)
  refine ⟨CubicCellComposition.image c b,v,by simpa [CubicCellComposition.image] using count,
    CubicCellComposition.fits A c W fit r b _ anc dir bs ds,?_⟩
  rwa [CubicCellComposition.formula,e,←eq,←ev] at yh
end CubicLevelCellDescent
