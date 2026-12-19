import CubicDualCoordinates

/-! Polynomial control in the reference height. One lower product
bound on the primal side puts the coefficients of a dual obstruction
at polynomial height, enabling the second use of Schmidt. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot

def Moderate (T x : ℝ*) : Prop := ∃ n : ℕ, |x| ≤ T^n
def ModerateV {ι : Type} (T : ℝ*) (x : Space ι) : Prop := ∀ i, Moderate T (x i)

namespace Moderate
variable {T a b : ℝ*} {ι κ : Type} {z : Space ι}

theorem slow (h : Slow T a) : Moderate T a := ⟨1,by simpa using h 1⟩
theorem lim (hd : Huge T) (h : Lim a) : Moderate T a := slow (hd.slow h)
theorem mul (ha : Moderate T a) (hb : Moderate T b) : Moderate T (a*b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨i+j,by rw [abs_mul,pow_add];exact mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)⟩

theorem add (hd : Huge T) (ha : Moderate T a) (hb : Moderate T b) : Moderate T (a+b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  let k := max i j
  have h₁ : |a| ≤ T^k := hi.trans (pow_le_pow_right₀ (hd Lim.one).le (le_max_left ..))
  have h₂ : |b| ≤ T^k := hj.trans (pow_le_pow_right₀ (hd Lim.one).le (le_max_right ..))
  refine ⟨k+1,(abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)⟩
  rw [pow_succ,← mul_two]
  exact mul_le_mul_of_nonneg_left (hd (Std.ofNat 2).lim).le (pow_nonneg hd.pos.le _)

theorem sum (hd : Huge T) {s : Finset ι} {f : ι → ℝ*}
    (h : ∀ i ∈ s, Moderate T (f i)) : Moderate T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact lim hd Lim.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add hd (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod (hd : Huge T) {s : Finset ι} {f : ι → ℝ*}
    (h : ∀ i ∈ s, Moderate T (f i)) : Moderate T (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty];exact lim hd Lim.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype ι]

theorem form (hd : Huge T) (hz : ModerateV T z) {l : Form ι} (hl : StdL l) :
    Moderate T (l z) := by
  rw [Form.expand]
  exact sum hd fun i _ => (hz i).mul (lim hd (hl (unitV_std i)).lim)

theorem map (hd : Huge T) (hz : ModerateV T z) {P : MapV ι κ} (hp : StdMap P) :
    ModerateV T (P z) := fun i => form hd hz (hp.row i)

theorem gauge (hd : Huge T) (hz : ModerateV T z) : Moderate T (CubicMin.gauge z) := by
  refine add hd (lim hd Lim.one) (sum hd fun i _ => ?_)
  simpa only [Moderate,abs_abs] using hz i

theorem id (x : Space ι) : ModerateV (CubicMin.gauge x) x := fun i =>
  ⟨1,by rw [pow_one];exact gauge_bound x i⟩

theorem inverse (hd : Huge T) (hz : ModerateV T z) (h : ¬Small T (∏ i, z i)) (i : ι) :
    Moderate T (z i)⁻¹ := by
  classical
  obtain ⟨hn,hu⟩ := (not_small_iff hd).mp h
  have hv := (prod hd (s := Finset.univ.erase i) (fun j _ => hz j)).mul (slow hu)
  rw [← Finset.prod_erase_mul _ z (Finset.mem_univ i)] at hn hv
  rw [mul_inv,← mul_assoc,mul_inv_cancel₀ (left_ne_zero_of_mul hn),one_mul] at hv
  exact hv

end Moderate

theorem small_product {T : ℝ*} {ι : Type} [Fintype ι] [Nonempty ι] {v : Space ι}
    (hd : Huge T) (h : ∀ i, Small T (v i)) : Small T (∏ i, v i) := by
  classical
  have aux (s : Finset ι) : Slow T (∏ i ∈ s, v i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty];exact hd.slow Lim.one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact ((h i).slow hd).mul ih
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← Finset.prod_erase_mul _ v (Finset.mem_univ i)]
  exact (aux _).mul_small (h i)

#print axioms Moderate.inverse
end CubicMin.Pivot
