import CubicCongruence

/-! One monic polynomial for a whole finite collection after clearing a common integral denominator. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois
open Polynomial


def relationPoly (d : ℕ) (f : ℕ → ℤ) : ℤ[X] :=
  X^(d+1) - ∑ i ∈ Finset.range (d+1), Polynomial.C (f i) * X^i

theorem tail_degree (d : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range (d+1), Polynomial.C (f i) * X^i).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]
                                          exact Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem monic (d f) : (relationPoly d f).Monic := by
  apply monic_X_pow_sub
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
    (Nat.lt_succ_of_le (tail_degree d f)))

theorem degree (d f) : (relationPoly d f).natDegree = d+1 := by
  unfold relationPoly
  rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  exact Nat.lt_succ_of_le (tail_degree d f)

theorem of_monic {p : ℤ[X]} (hp : p.Monic) :
    ∃ d f, relationPoly d f = X * p := by
  refine ⟨p.natDegree,fun i => -(X*p).coeff i,?_⟩
  have he := (monic_X.mul hp).as_sum
  rw [natDegree_X_mul hp.ne_zero] at he
  refine Eq.trans ?_ he.symm
  simp [relationPoly,Finset.sum_neg_distrib]

theorem common {ι : Type} [Fintype ι] (v : ι → K) :
    ∃ D d : ℕ, 0 < D ∧ ∃ f : ℕ → ℤ, ∀ i, aeval (D * v i) (relationPoly d f) = 0 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have : Algebra.IsAlgebraic ℤ K := Algebra.IsAlgebraic.trans ℤ ℚ K
  obtain ⟨z,hz,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image v)
  have ht (i : ι) : IsIntegral ℤ ((z.natAbs : K) * v i) := by
    have hh := h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [zsmul_eq_mul] at hh
    rcases le_total z 0 with he|he
    · have he' : (z.natAbs : K) = -(z : K) := by
        rw [← Int.cast_natCast,Int.ofNat_natAbs_of_nonpos he,Int.cast_neg]
      rw [he',neg_mul]
      exact hh.neg
    · have he' : (z.natAbs : K) = (z : K) := by
        rw [← Int.cast_natCast,Int.ofNat_natAbs_of_nonneg he]
      rw [he']
      exact hh
  have hv (i : ι) : ∃ p : ℤ[X], p.Monic ∧ aeval ((z.natAbs : K) * v i) p = 0 := by
    obtain ⟨p,hp,ep⟩ := ht i
    exact ⟨p,hp,ep⟩
  choose p hp ep using hv
  obtain ⟨d,f,hf⟩ := of_monic (monic_prod_of_monic Finset.univ p (fun i _ => hp i))
  refine ⟨z.natAbs,d,Int.natAbs_pos.mpr hz,f,fun i => ?_⟩
  rw [hf,map_mul,map_prod,Finset.prod_eq_zero (Finset.mem_univ i) (ep i),mul_zero]

#print axioms monic
#print axioms degree
#print axioms common
end CubicMin.Machine.Relation
