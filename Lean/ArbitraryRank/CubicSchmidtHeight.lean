import CubicTwoProducts

/-! Turn an inverse-power saving in the ultrapower into the precise
real inequality for a positive exponent in the Subspace Theorem. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
open Filter

theorem small_height {T p H : ℝ*} (hd : Huge T) (hp : Small T p) (hm : Moderate T H) :
    ∃ k : ℕ, k ≠ 0 ∧ |p|^k * H ≤ 1 := by
  by_cases he : p = 0
  · exact ⟨1,by decide,by simp [he]⟩
  have hn : ¬Slow T p⁻¹ := fun h => (not_small_iff hd).mpr ⟨he,h⟩ hp
  unfold Slow at hn
  push Not at hn
  obtain ⟨n,hn⟩ := hn
  have hn' : n ≠ 0 := by
    intro hh
    rw [hh,pow_zero] at hn
    exact (hd Lim.one).not_gt hn
  obtain ⟨m,hm⟩ := hm
  let k := n*(m+1)
  refine ⟨k,Nat.mul_ne_zero hn' (Nat.succ_ne_zero _),?_⟩
  have hh : H ≤ (|p|^k)⁻¹ := by
    rw [← inv_pow,← abs_inv,pow_mul]
    exact (le_abs_self _).trans (hm.trans
      ((pow_le_pow_right₀ (hd Lim.one).le (Nat.le_succ m)).trans
       (pow_le_pow_left₀ hd.pos.le hn.le _)))
  apply (mul_le_mul_of_nonneg_left hh (pow_nonneg (abs_nonneg p) k)).trans
  rw [mul_inv_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr he))]

theorem real_height {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : k ≠ 0)
    {v : ι → ℝ} (hv : ∃ i, v i ≠ 0) {p : ℝ} (h : ∀ i, p^k * |v i| ≤ 1) :
    p ≤ (⨆ i, |v i|) ^ (-(k:ℝ)⁻¹) := by
  obtain ⟨j,hj⟩ := hv
  let S := ⨆ i, |v i|
  have hs : 0 < S := (abs_pos.mpr hj).trans_le (le_ciSup (Finite.bddAbove_range (fun i => |v i|)) j)
  obtain ⟨i,-,hi⟩ := Finset.univ.exists_max_image (fun i => |v i|) Finset.univ_nonempty
  have he : S = |v i| := le_antisymm (ciSup_le fun j => hi j (Finset.mem_univ _))
    (le_ciSup (Finite.bddAbove_range (fun i => |v i|)) i)
  change p ≤ S ^ (-(k:ℝ)⁻¹)
  rw [Real.rpow_neg hs.le,← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hs _)).mpr
  apply le_of_pow_le_pow_left₀ hk zero_le_one
  rw [mul_pow,Real.rpow_inv_natCast_pow hs.le hk,one_pow,he]
  exact h i

theorem track_prod {κ : Type} {s : Finset κ} {u : ℕ → Space κ} {v : Space κ}
    (h : TrackV u v) : Track (fun n => ∏ i ∈ s, u n i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty];exact Std.one.track
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

variable {ι κ : Type} [Fintype ι] [Fintype κ] {z : Space ι} {P : MapV ι κ} {T : ℝ*}

theorem transfer_bound {u : ℕ → Space ι} (hu : TrackV u z)
    (hd : Huge T) (hm : ModerateV T z) (hp : StdMap P) (hs : Small T (∏ i, P z i)) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ᶠ n in along, ∀ j, |∏ i, P (u n) i|^k * |u n j| ≤ 1 := by
  obtain ⟨k,hk,he⟩ := small_height hd hs (Moderate.gauge hd hm)
  refine ⟨k,hk,eventually_all.mpr fun i => ?_⟩
  exact ((((track_prod (s := Finset.univ) (hp.onTrack hu)).abs.pow k).mul
    (hu i).abs).le Std.one.track).mp
      ((mul_le_mul_of_nonneg_left (gauge_bound z i) (pow_nonneg (abs_nonneg _) _)).trans he)

#print axioms transfer_bound
end CubicMin.Pivot
