import CubicUnitGroup

/-! Transfer for real matrices and the polynomial tests for a scaling.
All matrix equations are checked on arbitrary tracked vectors. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {ι β : Type} {f : Marked ι} {c : Cover f β}
  {g : Op ι} {M : ℕ → Op ι} {r t : Space β} {u w : ℕ → Space β}

def TrackOp (M : ℕ → Op ι) (g : Op ι) : Prop :=
  ∀ ⦃v x⦄, TrackV v x → TrackV (fun n => M n (v n)) (g x)

variable [Fintype ι]

theorem of_std_trackOp (h : ∀ n, StdMap (M n)) : ∃ g, TrackOp M g := by
  obtain ⟨X,hX⟩ := of_std_trackV (u := fun n => mat (M n)) fun n => (h n).mat
  exact ⟨lin X,fun _ _ hv => by simpa only [lin_mat] using hX.lin hv⟩

namespace Cover
variable [Fintype β]

theorem action_limit (hf : f.Real) (hg : TrackOp M g) (ht : TrackV w t)
    (h : ∀ᶠ n in along, c.Action (M n) (w n)) : c.Action g t := by
  have hr : StdMap c.rest := (c.alg_piece none).std
  constructor
  · intro x
    obtain ⟨v,hv⟩ := trackV x
    exact ((hf.1.onTrack (hg hv)).eq (hf.1.onTrack hv)).mpr (h.mono fun _ he => he.time _)
  · intro x y z
    obtain ⟨a,ha⟩ := trackV x
    obtain ⟨b,hb⟩ := trackV y
    obtain ⟨d,hd⟩ := trackV z
    exact ((hf.2.onTrack (hg ha) (hg hb) (hg hd)).eq (hf.2.onTrack ha hb hd)).mpr
      (h.mono fun _ he => he.preserves ..)
  · intro x
    obtain ⟨v,hv⟩ := trackV x
    exact ((hg (hr.onTrack hv)).eq (hr.onTrack hv)).mpr (h.mono fun _ he => he.left _)
  · intro x
    obtain ⟨v,hv⟩ := trackV x
    exact ((hr.onTrack (hg hv)).eq (hr.onTrack hv)).mpr (h.mono fun _ he => he.right _)
  · exact fun i => (ht i).pos.mpr (h.mono fun _ he => he.pos i)
  · intro i x
    obtain ⟨v,hv⟩ := trackV x
    have hy := (c.real i).1.onTrack hv
    exact ((hg hy).eq (hy.smul (ht i))).mpr (h.mono fun _ he => he.high i _)
  · intro i x
    obtain ⟨v,hv⟩ := trackV x
    exact (((c.real i).1.onTrack (hg hv)).eq (((c.real i).1.onTrack hv).smul (ht i))).mpr
      (h.mono fun _ he => he.high' i _)
  · intro i x
    obtain ⟨v,hv⟩ := trackV x
    exact ((hg ((c.real i).2.onTrack hv)).eq ((c.real i).2.onTrack (hg hv))).mpr
      (h.mono fun _ he => he.low i _)

omit [Fintype ι] [Fintype β] in
theorem approx_limit {C : ℕ} (hr : TrackV u r) (ht : TrackV w t)
    (h : ∀ᶠ n in along, Approx C (u n) (w n)) : Approx C r t :=
  fun i => ⟨(((hr i).mul (ht i)).le (Std.nat _).track).mpr
    (h.mono fun _ he => (he i).1),
    (Std.one.track.le (((hr i).mul (ht i)).mul (Std.nat _).track)).mpr
    (h.mono fun _ he => (he i).2)⟩

omit [Fintype ι] [Fintype β] in
theorem Approx.fits {C : ℕ} (h : Approx C r t) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, 0 < t i) : Fits r t := by
  intro i
  have hp := mul_pos (hr i) (ht i)
  exact ⟨(Std.nat C).lim.of_le hp.le (h i).1,
    (Std.nat C).lim.of_le (inv_nonneg.mpr hp.le)
      ((inv_le_iff_one_le_mul₀ hp).mpr (by rw [mul_comm];exact (h i).2))⟩

end Cover
#print axioms Cover.action_limit
end CubicMin
