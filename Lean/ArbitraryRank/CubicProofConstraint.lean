import CubicProofSpace
import CubicRelCheck

/-! Append the rational space equations as powers of two and one distinguished exponent for the right-hand side. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {m v : ℕ} {a : ℝ*} {L : Space (Fin m)}

def systemMatrix (v : ℕ) (L : Space (Fin m)) (a : ℝ*) :
    Option (Fin (count v)) → Option (Fin m) → ℝ*
  | none => pack a⁻¹ L
  | some i => pack 1 (fun j => (2 : ℝ*) ^ point m (atRow v i) j)

def tail (z : Option (Fin m) → ℤ) := fun i => z (some i)

def attach (b : ℤ) (z : Fin m → ℤ) : Option (Fin m) → ℤ
  | none => b
  | some i => z i

theorem powers_two (r : ℕ) (z : Fin m → ℤ) :
    (∏ i, ((2 : ℝ*) ^ point m r i) ^ z i) = 1 ↔ linear m r (zvec z) = 0 := by
  have he (s : Finset (Fin m)) :
      (∏ i ∈ s, ((2 : ℝ*) ^ point m r i) ^ z i) = (2 : ℝ*) ^ (∑ i ∈ s, point m r i * z i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ (by norm_num : (2:ℝ*) ≠ 0),
        zpow_mul]
  rw [he,zpow_eq_one_iff_right₀ (by norm_num) (by norm_num),linear,RCF.Level.grid,Int.cast_eq_zero]

theorem kernel (ha : 0 < a) (z : Option (Fin m) → ℤ) :
    Relation.Kernel (systemMatrix v L a) z ↔
      Relation.word L (tail z) = a ^ z none ∧ zvec (tail z) ∈ plane m v := by
  rw [Relation.Kernel,Option.forall,member]
  constructor
  · rintro ⟨h,h'⟩
    constructor
    · rw [Relation.word,Fintype.prod_option] at h
      change (a⁻¹) ^ z none * Relation.word L (tail z) = 1 at h
      rw [inv_zpow,inv_mul_eq_one₀ (zpow_ne_zero _ ha.ne')] at h
      exact h.symm
    intro i
    have hi := h' i
    rw [Relation.word,Fintype.prod_option] at hi
    change (1 : ℝ*) ^ z none * _ = 1 at hi
    rw [one_zpow,one_mul] at hi
    exact (powers_two _ _).mp hi
  rintro ⟨h,h'⟩
  constructor
  · rw [Relation.word,Fintype.prod_option]
    change (a⁻¹) ^ z none * Relation.word L (tail z) = 1
    rw [inv_zpow,inv_mul_eq_one₀ (zpow_ne_zero _ ha.ne'),h]
  intro i
  rw [Relation.word,Fintype.prod_option]
  change (1 : ℝ*) ^ z none * _ = 1
  rw [one_zpow,one_mul]
  exact (powers_two _ _).mpr (h' i)

#print axioms powers_two
#print axioms kernel
end CubicMin.Machine.Powers
