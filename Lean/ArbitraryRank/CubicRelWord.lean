import CubicRelPath

/-! Multiplicative evaluation at integral vectors and a denominator-free identity for path values. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois



variable {ι L : Type} [Fintype ι] [Field L] {v : ι → L} {z : ι → ℤ}

def word (v : ι → L) (z : ι → ℤ) : L := ∏ i, v i ^ z i

theorem word_add (hv : ∀ i, v i ≠ 0) (x y : ι → ℤ) :
    word v (x+y) = word v x * word v y := by
  simp only [word,Pi.add_apply,zpow_add₀ (hv _),Finset.prod_mul_distrib]

theorem word_neg (v : ι → L) (x : ι → ℤ) : word v (-x) = (word v x)⁻¹ := by
  simp only [word,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]

theorem word_ne (hv : ∀ i, v i ≠ 0) (x : ι → ℤ) : word v x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hv i)

theorem word_sub (hv : ∀ i, v i ≠ 0) (x y : ι → ℤ) (h : word v x = word v y) :
    word v (x-y) = 1 := by
  rw [sub_eq_add_neg,word_add hv,word_neg,h,mul_inv_cancel₀ (word_ne hv y)]

def scaled (D : ℕ) (v : ι → L) (x : ι → ℤ) := (D : L) ^ Fintype.card ι * word v (-x)

def remainder (R : ℕ) (z : ι → ℤ) (k : ℕ) (i : ι) : ℕ := ((k * z i) % R : ℤ).toNat

omit [Fintype ι] in
theorem rem_lt {R : ℕ} (hR : 0 < R) (z : ι → ℤ) (k : ℕ) (i : ι) :
    remainder R z k i < R := by
  have he := Int.emod_lt_of_pos ((k : ℤ) * z i) (show 0 < (R : ℤ) by omega)
  unfold remainder
  omega

omit [Fintype ι] in
theorem balance {R : ℕ} (hR : 0 < R) (z : ι → ℤ) (k : ℕ) (i : ι) :
    (-walk R z k) i * R + z i * k = (remainder R z k i : ℤ) := by
  simp only [remainder,walk,Pi.neg_apply]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  linarith [Int.emod_add_mul_ediv ((k : ℤ) * z i) (R : ℤ)]

theorem scaled_pow {R : ℕ} (hR : 0 < R) (hv : ∀ i, v i ≠ 0) (hz : word v z = 1) (D k : ℕ) :
    (scaled D v (walk R z k)) ^ R =
      ∏ i, (D : L) ^ (R - remainder R z k i) * ((D : L) * v i) ^ remainder R z k i := by
  rw [scaled,mul_pow,← Finset.card_univ,← Finset.prod_const,← Finset.prod_pow,
    ← mul_one ((word v _) ^ R),← one_pow k,← hz]
  simp only [word,← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow,← mul_assoc ((D:L) ^ (R - remainder R z k i)),← pow_add,Nat.sub_add_cancel (rem_lt hR z k i).le]
  congr 1
  rw [← zpow_natCast,← zpow_mul,← zpow_natCast ((v i) ^ z i),← zpow_mul,
    ← zpow_add₀ (hv i),balance hR,zpow_natCast]

#print axioms word_sub
#print axioms balance
#print axioms scaled_pow
end CubicMin.Machine.Relation
