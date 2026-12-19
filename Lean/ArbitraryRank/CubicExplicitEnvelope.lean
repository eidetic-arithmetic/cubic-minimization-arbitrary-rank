import CubicExplicitClosure
import CubicRelLink

/-! A single computable bound for the algebraic field data of every root of a coded equation. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Polynomial Machine.Relation
variable {B D d : ℕ} {f : ℕ → ℤ}


def dimLimit (B : ℕ) := (B+2)^(B+1)
def cap (B : ℕ) := fieldBound (dimLimit B) (B+1) (1+B) + dimLimit B * (1+B+B)

structure Certified (B D d : ℕ) (f : ℕ → ℤ) : Prop where
  pos : 0 < D
  den : D ≤ B
  deg : d ≤ B
  size : mass d f ≤ B

abbrev ambient (d : ℕ) (f : ℕ → ℤ) := cover (relationPoly d f)

theorem Certified.rank (h : Certified B D d f) :
    finrank ℚ (ambient d f) ≤ dimLimit B := by
  apply (degree_bound _).trans
  rw [Machine.Relation.degree,dimLimit]
  have := h.deg
  exact (Nat.pow_le_pow_left (show d+1+1 ≤ B+2 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem Certified.data (h : Certified B D d f) : Data (ambient d f) (cap B) := by
  have hc := root_count (relationPoly d f) Galois.K
  rw [Machine.Relation.degree] at hc
  apply Data.mono _ (Nat.le_add_right ..)
  apply field_bound h.rank (hc.trans (Nat.succ_le_succ h.deg))
    (generator (relationPoly d f)) _ _ (generator_ext _)
  · intro i
    exact ⟨_,Machine.Relation.monic d f,generator_root _ i⟩
  intro i σ
  apply (cauchy_image (generator_root _ i) σ.toRingHom).trans
  exact Nat.cast_le.mpr (Nat.add_le_add_left h.size 1)

theorem Certified.height (h : Certified B D d f) {z : ambient d f}
    (he : aeval (D * z) (relationPoly d f) = 0) : logHeight₁ z ≤ cap B := by
  apply (scalar_height h.rank h.pos he).trans
  apply Nat.cast_le.mpr
  apply Nat.le_add_left_of_le
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left h.size 1) h.den)

theorem Certified.realize (h : Certified B D d f) {x : ℝ*} (hx : Alg x)
    (he : Equation D d f x) :
    ∃ z : ambient d f, Galois.Rel x z.val ∧ logHeight₁ z ≤ cap B := by
  obtain ⟨a,ha⟩ := Galois.exists_right hx
  have hq := (relate_equation ha).mp he
  let L := ambient d f
  have hs : (D:Galois.K)*a ∈ L := IntermediateField.subset_adjoin ℚ _ (mem_rootSet.mpr
    ⟨(Machine.Relation.monic d f).ne_zero,hq⟩)
  have hd : (D:Galois.K) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hm := L.mul_mem (L.inv_mem (L.natCast_mem D)) hs
  rw [inv_mul_cancel_left₀ hd] at hm
  let z : L := ⟨a,hm⟩
  refine ⟨z,ha,h.height ?_⟩
  apply L.val.injective
  change L.val.restrictScalars ℤ (aeval (D*z) (relationPoly d f)) = _
  rw [← aeval_algHom_apply,map_mul,map_natCast,map_zero]
  exact hq

#print axioms Certified.data
#print axioms Certified.realize
end CubicMin.Explicit
