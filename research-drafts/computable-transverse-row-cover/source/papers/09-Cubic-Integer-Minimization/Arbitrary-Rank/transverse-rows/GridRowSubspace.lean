import GridRowTrace
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.FieldTheory.Normal.Defs

/-! The numerical Subspace Theorem gives a uniform bounded integer row on
the integer small-product locus. The low-height branch uses primitive
coordinates and the high-height branch uses the normalized trace. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

namespace GridRow

open NumberField Module
open EffectiveSubspace.Arithmetic.Roth.Subspace
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def size {s : ℕ} (z : Fin s → ℤ) : ℝ := ⨆ i, |(z i : ℝ)|

theorem abs_le_size {s : ℕ} (z : Fin s → ℤ) (i : Fin s) : |(z i : ℝ)| ≤ size z :=
  Finite.le_ciSup_of_le i le_rfl

private theorem size_le {s : ℕ} [NeZero s] {z : Fin s → ℤ} {M : ℝ}
    (hw : ∀ i, |(z i : ℝ)| ≤ M) : size z ≤ M := ciSup_le hw

private theorem one_le_size {s : ℕ} {z : Fin s → ℤ} (hz : z ≠ 0) : 1 ≤ size z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have hi' : 0 < |z i| := abs_pos.mpr hi
  apply le_trans _ (abs_le_size z i)
  exact_mod_cast (show 1 ≤ |z i| by omega)

private theorem intVec_ne {s : ℕ} {z : Fin s → ℤ} (hz : z ≠ 0) : (intVec z : Fin s → K) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact fun he => hi (Int.cast_eq_zero.mp (congrFun he i))

omit [NumberField K] in
private theorem infinite_int {s : ℕ} (w : InfinitePlace K) (z : Fin s → ℤ) :
    infiniteNorm w (intVec z) = size z := by
  unfold infiniteNorm intVec size
  simp only [InfinitePlace.map_intCast, Int.norm_eq_abs]

/-- The coprime-integer finite-place calculation works over any number field. -/
private theorem finite_primitive {s : ℕ} [NeZero s] {z : Fin s → ℤ}
    (v : FinitePlace K) (hz : Finset.univ.gcd z = 1) : finiteNorm v (intVec z) = 1 := by
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  have H (n : ℤ) : v n ≤ 1 := hv.apply_intCast_le_one (map_zero_le v 1) (map_one v)
    (map_neg_eq_map v)
  obtain ⟨f, hf⟩ := Finset.gcd_eq_sum_mul .univ z
  apply_fun v at hf
  simp_rw [hz, Int.cast_one, map_one, Int.cast_sum, Int.cast_mul] at hf
  replace hf := hf.trans_le hv.apply_sum_univ_le
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ v (z i * f i))
  rw [← hi, map_mul] at hf
  replace hf : 1 ≤ v (z i) := hf.trans <| mul_le_of_le_one_right (apply_nonneg v _) (H _)
  exact le_antisymm (ciSup_le (H <| z ·)) <| Finite.le_ciSup_of_le i hf

private theorem height_primitive {s : ℕ} [NeZero s] {z : Fin s → ℤ}
    (hz : Finset.univ.gcd z = 1) : affineHeight (intVec z : Fin s → K) = Real.log (size z) := by
  simp only [affineHeight, relativeLogHeight, infinite_int, finite_primitive _ hz,
    finprod_eq_one_of_forall_eq_one (fun _ => rfl), mul_one]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.log_pow, mul_comm]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (finrank_pos (R := ℚ) (M := K)).ne')

/-- The unnormalized product in the chosen complex embedding of the normal closure. -/
def raw {s : ℕ} (e : K →+* ℂ) (F : Fin s → Fin s → K) (z : Fin s → ℤ) : ℝ :=
  ∏ i, ‖e (F i ⬝ᵥ intVec z)‖

omit [NumberField K] in
private theorem raw_nonneg {s : ℕ} (e : K →+* ℂ) (F : Fin s → Fin s → K) (z : Fin s → ℤ) :
    0 ≤ raw e F z := Finset.prod_nonneg fun _ _ => norm_nonneg _

omit [NumberField K] in
private theorem raw_scale {s : ℕ} {g : ℤ} (hg : 0 ≤ g) (e : K →+* ℂ)
    (F : Fin s → Fin s → K) (z : Fin s → ℤ) :
    raw e F (fun i => g * z i) = (g : ℝ) ^ s * raw e F z := by
  unfold raw
  have hc : (∏ _ : Fin s, (g : ℝ)) = (g : ℝ) ^ s := by simp
  rw [← hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hfactor : F i ⬝ᵥ intVec (fun j => g * z j) = (g : K) * (F i ⬝ᵥ intVec z) := by
    simp only [dotProduct, intVec, Int.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hfactor, map_mul, map_intCast, norm_mul, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hg)]

private theorem normalized_product {s R : ℕ} (e : K →+* ℂ) (F : Fin s → Fin s → K)
    (L : Fin R → Fin s → K) (fI : InfinitePlace K → Fin s → Fin R)
    (fF : FinitePlace K → Fin s → Fin R) (z : Fin s → ℤ)
    (restore : ∀ (w : InfinitePlace K) i, w (L (fI w i) ⬝ᵥ intVec z) = ‖e (F i ⬝ᵥ intVec z)‖) :
    leftHandSide L ∅ fI fF (intVec z) =
      (raw e F z / size z ^ s) ^ finrank ℚ K := by
  rw [leftHandSide, Finset.prod_empty, mul_one, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  simp only [infinite_int, restore]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_pow, Finset.prod_div_distrib]
  simp [raw]

private theorem product_saving {s : ℕ} (e : K →+* ℂ) (F : Fin s → Fin s → K)
    {z : Fin s → ℤ} (hz : z ≠ 0) {δ η : ℝ} (hη : η ≤ δ)
    (ht : raw e F z * size z ^ δ ≤ 1) :
    (raw e F z / size z ^ s) ^ finrank ℚ K ≤
      Real.exp (-(s + η) * finrank ℚ K * Real.log (size z)) := by
  have hz1 := one_le_size hz
  have hp : 0 < size z := zero_lt_one.trans_le hz1
  have htest : raw e F z * size z ^ η ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz1 hη)
      (raw_nonneg ..)).trans ht
  have hu : raw e F z ≤ size z ^ (-η) := by
    rw [Real.rpow_neg hp.le, ← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).2 htest
  have hq : raw e F z / size z ^ s ≤ size z ^ (-(s + η)) := calc
    _ ≤ size z ^ (-η) / size z ^ s := div_le_div_of_nonneg_right hu (by positivity)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_sub hp]; congr 1; ring
  apply (pow_le_pow_left₀ (div_nonneg (raw_nonneg ..) (by positivity)) hq _).trans
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, Real.rpow_def_of_pos hp]
  ring_nf
  exact le_rfl

private theorem short_from_size {s : ℕ} (hs : 2 ≤ s) {z : Fin s → ℤ} (hz : z ≠ 0)
    {cap : ℕ} (hcap : size z ≤ cap) : Short z cap := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  obtain ⟨i, hij⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) j
  let a : Fin s → ℤ := Pi.single i (z j) - Pi.single j (z i)
  have hzi (k : Fin s) : |z k| ≤ (cap : ℤ) := by
    exact_mod_cast (abs_le_size z k).trans hcap
  have hi : a i = z j := by simp [a, hij.symm]
  refine ⟨a, fun e => hj (hi.symm.trans (congrFun e i)), ?_, ?_⟩
  · intro k
    by_cases e : k = i
    · rw [e, hi]
      exact hzi j
    by_cases e' : k = j
    · rw [e']
      simpa [a, Pi.single_apply, hij] using hzi i
    have hzero : a k = 0 := by simp [a, e, e']
    simp [hzero]
  rw [show a = _ from rfl, sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm (z i), sub_self]

/-- Both branches of the actual numerical theorem yield an integer row.
`restore` identifies the chosen frame values at every infinite place.
The cap is fixed across lattice points and across choices of ambient width `M`. -/
theorem short_of_subspace {s R parameter degree outputHeight cap : ℕ}
    (subspace : EffectiveSubspace.Statement) (hs : 2 ≤ s)
    (e : K →+* ℂ) (F : Fin s → Fin s → K)
    (L : Fin R → Fin s → K) (fI : InfinitePlace K → Fin s → Fin R)
    (fF : FinitePlace K → Fin s → Fin R) (frames : Frames L ∅ fI fF)
    (restore : ∀ (w : InfinitePlace K) i (z : Fin s → ℤ),
      w (L (fI w i) ⬝ᵥ intVec z) = ‖e (F i ⬝ᵥ intVec z)‖)
    (degree_le : finrank ℚ K ≤ degree)
    (output_le : 4 ^ s * (s + 1) ^ 2 * (1 + listHeight L) ≤ (outputHeight : ℝ))
    (small_cap : Real.exp (singleBound s R (finrank ℚ K) parameter *
      (1 + listHeight L + Real.log |(discr K : ℝ)|)) ≤ (cap : ℝ))
    (large_cap : traceLimit degree s (degree * outputHeight) ≤ cap)
    {δ : ℝ} (saving_le : 1 / ((parameter : ℝ) + 1) ≤ δ)
    {z : Fin s → ℤ} (hz : z ≠ 0) {M : ℝ}
    (hM : ∀ i, |(z i : ℝ)| ≤ M)
    (test : raw e F z * M ^ δ ≤ 1) : Short z cap := by
  let : NeZero s := ⟨by omega⟩
  let g := Finset.univ.gcd z
  obtain ⟨p, hp, primitive⟩ := Finset.extract_gcd z Finset.univ_nonempty
  have hz' (i : Fin s) : z i = g * p i := hp i (Finset.mem_univ i)
  have hne : p ≠ 0 := by
    intro h
    apply hz
    funext i
    simp [hz', h]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  have hg : 0 < g := by
    have hnonneg : 0 ≤ g := Finset.Int.finsetGcd_nonneg
    have hnonzero : g ≠ 0 := by
      intro he
      exact hj (by simp [hz', he])
    omega
  have hg1 : 1 ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have hsize : size p ≤ M := by
    apply size_le
    intro i
    specialize hM i
    rw [hz', Int.cast_mul, abs_mul, abs_of_nonneg (zero_le_one.trans hg1)] at hM
    exact (le_mul_of_one_le_left (abs_nonneg _) hg1).trans hM
  have hscale : raw e F p ≤ raw e F z := by
    have he : z = fun i => g * p i := funext hz'
    rw [he, raw_scale hg.le]
    exact le_mul_of_one_le_left (raw_nonneg ..) (one_le_pow₀ hg1)
  have hd : 0 ≤ δ := le_trans (by positivity) saving_le
  have hp0 : 0 ≤ size p := zero_le_one.trans (one_le_size hne)
  have hprod : raw e F p * size p ^ δ ≤ 1 := by
    exact (mul_le_mul hscale (Real.rpow_le_rpow hp0 hsize hd)
      (Real.rpow_nonneg hp0 _) (raw_nonneg ..)).trans test
  have hheight : affineHeight (intVec p : Fin s → K) = Real.log (size p) := height_primitive primitive
  let cutoff := singleBound s R (finrank ℚ K) parameter *
    (1 + listHeight L + Real.log |(discr K : ℝ)|)
  have row : Short p cap := by
    by_cases! hsmall : affineHeight (intVec p : Fin s → K) ≤ cutoff
    · refine short_from_size hs hne ((?_ : size p ≤ Real.exp cutoff).trans small_cap)
      rw [hheight] at hsmall
      exact (Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_size hne))).mp hsmall
    · have htest : leftHandSide L ∅ fI fF (intVec p) ≤
          Real.exp (-(s + 1 / ((parameter : ℝ) + 1)) * finrank ℚ K * affineHeight (intVec p : Fin s → K)) := by
        rw [normalized_product _ F _ _ _ _ (fun w i => restore w i p), hheight]
        exact product_saving e F hne saving_le hprod
      have hcut : singleBound s R (finrank ℚ K) parameter *
          (1 + listHeight L + Real.log |(discr K : ℝ)| +
            ∑ v ∈ (∅ : Finset (FinitePlace K)), Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) <
          affineHeight (intVec p : Fin s → K) := by
        simpa only [Finset.sum_empty, add_zero, cutoff] using hsmall
      obtain ⟨y, hy, he, hh⟩ := subspace s R parameter K L ∅ fI fF hs frames _
        (intVec_ne hne) htest hcut
      obtain ⟨a, ha, hab, hae⟩ := trace_short degree_le hy he (hh.trans output_le)
      exact ⟨a, ha, fun i => (hab i).trans (Int.ofNat_le.mpr large_cap), hae⟩
  obtain ⟨a, ha, hab, hae⟩ := row
  refine ⟨a, ha, hab, ?_⟩
  unfold dotProduct at *
  have he : (∑ i, a i * z i) = g * ∑ i, a i * p i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hz']; ring
  rw [he, hae, mul_zero]

end GridRow
