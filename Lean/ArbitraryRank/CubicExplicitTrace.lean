import CubicExplicitNorthcott

/-! Descend one normalized relation by clearing denominators and taking the ordinary trace. The coordinate equal to one ensures a nonzero row. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]


theorem common_den {b : ℕ} {x : ι → K} (hh : ∀ i, logHeight₁ (x i) ≤ b) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (3^b)^(card ι) ∧ ∀ i, IsIntegral ℤ (N*x i) := by
  choose d hd hc hi using fun i => short_den (hh i)
  refine ⟨∏ i, d i,Finset.prod_pos fun i _ => hd i,?_,?_⟩
  · simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => Nat.zero_le (d i)) (fun i _ => hc i)
  intro i
  obtain ⟨c,he⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [he,Nat.cast_mul,mul_comm (d i : K),mul_assoc]
  exact (isIntegral_natCast _).mul (hi _)

omit [Fintype ι] in
theorem trace_bound {N b : ℕ} {x : K} (hh : logHeight₁ x ≤ b)
    (hi : IsIntegral ℤ ((N:K)*x)) :
    ∃ a : ℤ, (a:ℚ) = Algebra.trace ℚ K (N*x) ∧
      |a| ≤ ((finrank ℚ K * (N * 3^b):ℕ):ℤ) := by
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hi)
  refine ⟨a,ha,?_⟩
  have he := congrArg (algebraMap ℚ ℂ) (show (a:ℚ) = _ from ha)
  rw [map_intCast,trace_eq_sum_embeddings] at he
  have hs : ‖(a:ℂ)‖ ≤ ∑ _ : K →ₐ[ℚ] ℂ, (N:ℝ)*3^b := by
    rw [he]
    apply (norm_sum_le ..).trans
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      ((InfinitePlace.le_iff_le x _).mp (place_le hh) σ.toRingHom) (Nat.cast_nonneg _)
  rw [Complex.norm_intCast,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,AlgHom.card] at hs
  exact_mod_cast hs

def rowLimit (d m b : ℕ) := d * ((3^b)^m * 3^b)

def Short (z : ι → ℤ) (c : ℕ) :=
  ∃ a : ι → ℤ, a ≠ 0 ∧ (∀ i, |a i| ≤ (c:ℤ)) ∧ a ⬝ᵥ z = 0

theorem trace_row {d b : ℕ} (hd : finrank ℚ K ≤ d) {z : ι → ℤ} {x : ι → K}
    (hh : ∀ i, logHeight₁ (x i) ≤ b) {j} (hj : x j = 1)
    (he : x ⬝ᵥ (fun i => (z i:K)) = 0) : Short z (rowLimit d (card ι) b) := by
  obtain ⟨N,hn,hN,hi⟩ := common_den hh
  choose a ha hb using fun i => trace_bound (hh i) (hi i)
  refine ⟨a,?_,fun i => (hb i).trans (Int.ofNat_le.mpr
    (Nat.mul_le_mul hd (Nat.mul_le_mul_right _ hN))),?_⟩
  · intro h
    have ht := ha j
    rw [h,Pi.zero_apply,Int.cast_zero,hj,mul_one,← map_natCast (algebraMap ℚ K) N,
      Algebra.trace_algebraMap,nsmul_eq_mul] at ht
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
      (Nat.cast_ne_zero.mpr hn.ne')) ht.symm
  have ht : ∑ i, z i • ((N:K) * x i) = 0 := by
    rw [← mul_zero (N:K),← he,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [zsmul_eq_mul];ring
  have ht' := congrArg (Algebra.trace ℚ K) ht
  simp only [map_sum,map_zsmul,← ha,map_zero] at ht'
  simp only [zsmul_eq_mul,mul_comm (↑(z _) : ℚ)] at ht'
  unfold dotProduct
  exact_mod_cast ht'

#print axioms trace_row
end CubicMin.Explicit
