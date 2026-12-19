import CubicExplicitPlaces
import CubicExplicitChange

/-! Remove the local maxima from the tested product. On units the denominator is an exact power of the relative height. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {ι κ : Type} [Fintype ι] [Fintype κ]


open Fintype (card)
variable (T : Finset (FinitePlace K))

def localSize (x : ι → K) :=
  (∏ w : InfinitePlace K, normAt w.val x ^ w.mult) *
    ∏ v ∈ T, normAt v.val x

def raw (L : κ → ι → K) (p : InfinitePlace K → ι → κ)
    (q : FinitePlace K → ι → κ) (x : ι → K) :=
  (∏ w : InfinitePlace K, (∏ i, w (L (p w i) ⬝ᵥ x))^w.mult) *
    ∏ v ∈ T, ∏ i, v (L (q v i) ⬝ᵥ x)

omit [Fintype κ] in
theorem quotient (L : κ → ι → K) (p : InfinitePlace K → ι → κ)
    (q : FinitePlace K → ι → κ) (x : ι → K) :
    tested L T p q x = raw T L p q x / (localSize T x)^(card ι) := by
  simp only [tested,raw,localSize,Finset.prod_pow,Finset.prod_div_distrib,div_pow,
    Finset.prod_const,Finset.card_univ,← div_mul_div_comm,mul_pow]
  congr 2
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => pow_right_comm ..

omit [Fintype ι] in
theorem on_units {x : ι → K} (h : x ≠ 0) (hu : ∀ i, UnitAt T (x i)) :
    localSize T x = mulHeight x := by
  have : Nonempty ι := ⟨(Function.ne_iff.mp h).choose⟩
  rw [NumberField.mulHeight_eq h]
  refine congrArg (fun u => _ * u) (finprod_eq_prod_of_mulSupport_subset
    (fun v : FinitePlace K => normAt v.val x) ?_).symm
  intro v hv
  by_contra e
  apply hv
  have hh (i) : v.val (x i) = 1 := hu i v e
  simp [normAt,hh]

theorem unit_product (x : ι → K) (hn : ∀ i, x i ≠ 0) (hu : ∀ i, UnitAt T (x i)) :
    (∏ w : InfinitePlace K, (∏ i, w (x i))^w.mult) * (∏ v ∈ T, ∏ i, v (x i)) = 1 := by
  simp_rw [← Finset.prod_pow]
  rw [Finset.prod_comm,Finset.prod_comm (s := T),← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have h := prod_abs_eq_one (hn i)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) ?_] at h
  · exact h
  exact fun v hv => by_contra fun e => hv (hu i v e)

omit [Fintype κ] in
theorem normalized {x : ι → K} {L : κ → ι → K} {p : InfinitePlace K → ι → κ}
    {q : FinitePlace K → ι → κ} (B : ℝ)
    (h : mulHeight x ≤ localSize T x) (hr : raw T L p q x ≤ Real.exp (-B * logHeight x)) :
    tested L T p q x ≤ Real.exp (-(card ι + B) * logHeight x) := by
  rw [quotient,show -(card ι + B) * logHeight x =
    -B * logHeight x - card ι * logHeight x by ring,Real.exp_sub,Real.exp_nat_mul,
    logHeight_eq_log_mulHeight,Real.exp_log (mulHeight_pos _)]
  exact div_le_div₀ (Real.exp_pos _).le hr (pow_pos (mulHeight_pos _) _)
    (pow_le_pow_left₀ (mulHeight_pos _).le h _)

#print axioms normalized
end CubicMin.Explicit
