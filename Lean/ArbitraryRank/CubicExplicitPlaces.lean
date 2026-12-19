import CubicExplicitStatement

/-! Every finite place supporting a nonzero element contributes its full logarithmic norm to the two scalar heights. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {ι κ : Type} [Fintype ι] [Fintype κ]


def price (T : Finset (FinitePlace K)) : ℝ :=
  ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

theorem norm_one (v : FinitePlace K) :
    (1:ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

theorem price_nonneg (T : Finset (FinitePlace K)) : 0 ≤ price T :=
  Finset.sum_nonneg fun v _ => Real.log_nonneg (norm_one v).le

theorem price_union (S T : Finset (FinitePlace K)) : price (S ∪ T) ≤ price S + price T :=
  (le_add_of_nonneg_right (price_nonneg (S ∩ T))).trans_eq Finset.sum_union_inter

def UnitAt (T : Finset (FinitePlace K)) (x : K) := ∀ v ∉ T, v x = 1

theorem place_cost {x : K} (hx : x ≠ 0) (v : FinitePlace K) (h : v x ≠ 1) :
    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ (v x).posLog + (v x⁻¹).posLog := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := by intro e; apply hx; rw [e,map_zero,zero_div]
  let D : ℝ := ↑(Ideal.absNorm v.maximalIdeal.asIdeal)
  have hd : 1 < D := norm_one v
  have hd' : 0 < D := zero_lt_one.trans hd
  let r := multiplicity v.maximalIdeal.asIdeal (Ideal.span {a})
  let s := multiplicity v.maximalIdeal.asIdeal (Ideal.span {b})
  have he : v (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) = D^s / D^r := by
    rw [map_div₀]
    have e1 : v (a : K) * D^r = 1 := v.apply_mul_absNorm_pow_eq_one ha
    have e2 : v (b : K) * D^s = 1 := v.apply_mul_absNorm_pow_eq_one hb'
    change v (a : K) / v (b : K) = _
    rw [← eq_div_iff (by positivity : D^r ≠ 0)] at e1
    rw [← eq_div_iff (by positivity : D^s ≠ 0)] at e2
    rw [e1,e2,one_div,one_div,inv_div_inv]
  rw [he] at h
  rw [map_inv₀,he,inv_div]
  have hi : r ≠ s := by
    intro e
    apply h
    rw [e,div_self (by positivity)]
  have aux (m n : ℕ) (h' : m < n) : Real.log D ≤ (D^n / D^m).posLog := by
    refine le_trans ?_ (le_max_right 0 _)
    apply Real.log_le_log hd'
    rw [le_div_iff₀ (by positivity),mul_comm,← pow_succ]
    exact pow_le_pow_right₀ hd.le h'
  rcases lt_or_gt_of_ne hi with h'|h'
  · exact le_add_of_le_of_nonneg (aux _ _ h') Real.posLog_nonneg
  · exact le_add_of_nonneg_of_le Real.posLog_nonneg (aux _ _ h')

theorem unit_price {x : K} (hx : x ≠ 0) :
    ∃ T, UnitAt T x ∧ price T ≤ 2 * logHeight₁ x := by
  let u : Set (FinitePlace K) := {v | v x ≠ 1}
  have hu : u.Finite := FinitePlace.hasFiniteMulSupport hx
  let T := hu.toFinset
  have ht (v : FinitePlace K) : v ∈ T ↔ v x ≠ 1 := hu.mem_toFinset
  have h : UnitAt T x := fun v hv => by_contra fun he => hv ((ht v).mpr he)
  have aux {y : K} (hy : UnitAt T y) : ∑ v ∈ T, (v y).posLog ≤ logHeight₁ y := by
    rw [NumberField.logHeight₁_eq]
    apply le_add_of_nonneg_of_le
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    apply le_of_eq
    symm
    apply finsum_eq_sum_of_support_subset
    intro v hv
    by_contra e
    apply hv
    simp [hy v e]
  refine ⟨T,h,(Finset.sum_le_sum fun v hv => place_cost hx v ((ht v).mp hv)).trans ?_⟩
  rw [Finset.sum_add_distrib,two_mul]
  refine add_le_add (aux h) ?_
  have hi : UnitAt T x⁻¹ := fun v hv => by rw [map_inv₀,h v hv,inv_one]
  simpa only [logHeight₁_inv] using aux hi

#print axioms price_union
#print axioms unit_price
end CubicMin.Explicit
