import CubicGenericIntegers

/-! Reduction of the affine frame assertion to a homogeneous arithmetic
lemma. At a generic integral vector a nonzero dual integer row cannot
be a sum of algebraic rows whose separate contributions at the vector
are all smaller than a fixed inverse power of the height. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
open Filter ScaleRows
variable {ι τ : Type} [Fintype ι] [Fintype τ]

def NoObstruction : Prop :=
  ∀ {ι τ : Type} [Fintype ι] [Fintype τ] {x : Space ι} {a : Space τ}
    {l : τ → Form ι}, Generic x → HIntV x → Huge (gauge x) →
    (∀ i, AlgL (l i)) → (∀ i, Small (gauge x) (a i * l i x)) →
    (∀ j, HInt ((∑ i, a i • l i : Form ι) (unitV j))) → (∑ i, a i • l i : Form ι) = 0

theorem power_small {T x B : ℝ*} {m : ℕ} (hT : Huge T) (hb : Lim B)
    (he : |x|^m * T ≤ B) : Small T x := by
  by_contra hn
  obtain ⟨hx,hs⟩ := (not_small_iff hT).mp hn
  have hh := (hs.abs.pow hT m).mul (hT.slow hb)
  apply hT.not_slow
  apply hh.of_le hT.pos.le
  have hu := mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg x⁻¹) m)
  rw [abs_inv]
  rwa [← mul_assoc,← mul_pow,abs_inv,inv_mul_cancel₀ (abs_ne_zero.mpr hx),one_pow,one_mul] at hu

theorem obstruction {x : Space ι} {u : ℕ → Space ι} {l : τ → Form ι} {m : ℕ}
    (H : NoObstruction) (hg : Generic x) (hz : HIntV x) (hd : Huge (gauge x))
    (hu : TrackV u x) (hl : ∀ i, AlgL (l i)) (ho : ∀ᶠ n in along, Obstruction l (u n) m) :
    False := by
  classical
  let y := fun a : Space τ => (∑ i, a i • l i : Form ι)
  let P := fun (n : ℕ) (a : Space τ) => IntL (y a) ∧ y a ≠ 0 ∧
    ∀ i, |a i * l i (u n)|^m * gauge (u n) ≤ (C τ)^m
  have ex (n) : ∃ a, StdV a ∧ (Obstruction l (u n) m → P n a) := by
    by_cases h : Obstruction l (u n) m
    · obtain ⟨w,a,hz',hn,ha,hb,rfl⟩ := h
      exact ⟨a,ha,fun _ => ⟨hz',hn,hb⟩⟩
    exact ⟨0,StdV.zero,fun h' => (h h').elim⟩
  choose a ha he using ex
  have hp : ∀ᶠ n in along, P n (a n) := ho.mono fun n hn => he n hn
  obtain ⟨b,hb⟩ := of_std_trackV ha
  have ht (j) : Track (fun n => y (a n) (unitV j)) (y b (unitV j)) := by
    simp only [y,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact Track.sum (u := fun n i => a n i * l i (unitV j)) fun i _ =>
      (hb i).mul ((hl i).std (unitV_std j)).track
  have he' : y b = 0 := by
    refine H hg hz hd hl (fun i => ?_) (fun j => (ht j).hint (hp.mono fun _ h => h.1 j))
    apply power_small (m := m) hd ((c_std τ).lim.pow m)
    apply (((((hb i).mul ((hl i).std.onTrack hu)).abs.pow m).mul hu.gauge).le
      ((c_std τ).track.pow m)).mpr
    exact hp.mono fun _ h => h.2.2 i
  have ht' : ∀ᶠ n in along, ∀ j, y (a n) (unitV j) = 0 :=
    eventually_all.mpr fun j => (ht j).zero.mp (by rw [he',LinearMap.zero_apply])
  obtain ⟨n,hn,hh⟩ := (hp.and ht').exists
  exact hn.2.1 (LinearMap.ext fun z => by rw [Form.expand];simp [hh])

theorem frame (H : NoObstruction) : AffineFrame := by
  classical
  intro k r l hl
  let m := (r+1)*2
  let G := fun z : Space (Index k) => z none = 1 ∧ ¬Good l (spatial z) m
  by_contra hn
  have he (E : Finset (Form (Index k))) (hE : ∀ a ∈ E, RatL a ∧ a ≠ 0) :
      ∃ x, ZedV x ∧ G x ∧ ∀ a ∈ E, a x ≠ 0 := by
    by_contra he'
    apply hn
    refine ⟨E,cost (Fin k) (Fin (r+1)) m,cost_pos ..,hE,fun x hx hh => ?_⟩
    by_contra bad
    exact he' ⟨aff x,hx.aff,⟨rfl,bad⟩,hh⟩
  obtain ⟨x,u,hg,hz,hu,ha,hb⟩ := generic_test G he
  by_cases e : k = 0
  · subst k
    exact (hb 0).2 ⟨LinearMap.id,fun _ h => h,Function.injective_id,
      fun _ j => Fin.elim0 j⟩
  let : Nonempty (Fin k) := ⟨⟨0,Nat.pos_of_ne_zero e⟩⟩
  have hd := generic_large hg hz
  have hs : ∀ᶠ n in along, ∀ i, added l i (u n) = 0 → added l i = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases he' : added l i = 0
    · exact Eventually.of_forall fun _ _ => he'
    have hi := (added_alg hl i).std
    have hn' : ∀ᶠ n in along, added l i (u n) ≠ 0 :=
      Ultrafilter.eventually_not.mpr fun hh => he' (independent hg hz hi ((hi.onTrack hu).zero.mpr hh))
    exact hn'.mono fun _ hh h => (hh h).elim
  apply obstruction (m := m) H hg hz hd hu (added_alg hl)
  filter_upwards [hs] with n hh
  rcases scaled (fun i => (added_alg hl i).std) Sum.inr (fun _ => rfl)
      (ha n).std hh (m := m) (by unfold m;omega) with ⟨R,-,hr,hf⟩|h
  · have hz' : u n = aff (spatial (u n)) := by
      funext i
      cases i with
      | none => exact (hb n).1
      | some i => rfl
    rw [hz'] at hr hf
    exact ((hb n).2 (horizontal (fun i => ha n (some i)) hr hf)).elim
  · exact h

#print axioms frame
end CubicMin.Pivot
