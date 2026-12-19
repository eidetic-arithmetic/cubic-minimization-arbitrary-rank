import CubicEscapeCone
import CubicStage

/-! Two unconditional certificate systems for boundedness of the
integer cubic. For a lower certificate one needs just a real lower
bound after finitely many tests of linear lattice levels. Counter-
certificates use leading signs and returns at ordinary lattice points. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {n : ℕ} {p : Input n} {x : Space (Fin n)} {b : ℕ}

def LinearStage (b : ℕ) (x : Space (Fin n)) : Prop :=
  ∀ ⦃k⦄ (s : Slice n k), s.Tested b → ∀ ⦃y⦄, StdV y → s.atPoint y = x → Levels b y

theorem ZedV.linearStage (h : ZedV x) (b : ℕ) : LinearStage b x :=
  fun _ s _ y _ he _ _ _ _ => ⟨y,(s.zed_iff _).mp (he.symm ▸ h),rfl⟩

theorem LinearStage.limit {u : ℕ → Space (Fin n)} (hu : TrackV u x)
    (h : ∀ b, LinearStage b (u b)) : LinearCuts x := by
  intro k s y he l hl ht
  obtain ⟨v,hv⟩ := trackV y
  have he' := ((s.onTrack hv).eq hu).mp he
  have hl' : ∀ᶠ (b : ℕ) in along, ∀ j, |l (unitV j)| ≤ (b : ℝ*) :=
    eventually_all.mpr fun j => (hl j).std.track.bound (hl j).std.lim
  have hT := hl.rat.std.onTrack hv
  have hi : ∀ᶠ b in along, ∃ w, ZedV w ∧ l w = l (v b) := by
    filter_upwards [s.tested,he',hl',hT.bound ht] with b hs he'' hb ht'
    exact h b s hs (hv.std b) he'' hl hb ht'
  have hz : ∀ᶠ b in along, Zed (l (v b)) := hi.mono fun _ ⟨_,hz,hw⟩ => hw ▸ hl.eval hz
  obtain ⟨_,⟨w,hw,he⟩,hh⟩ := (hi.and (hT.attains ht hz)).exists
  exact ⟨w,hw,he.trans hh⟩

namespace Input

def LowerTest (p : Input n) (b : ℕ) : Prop :=
  ∀ x, StdV x → p.admissible x → LinearStage b x → -(b:ℝ*) ≤ p.eval x

def SafeTest (p : Input n) (b : ℕ) : Prop :=
  ∀ ⦃k⦄ (s : Slice n k), s.Tested b → p.admissible s.o →
    (s.model p).Leading ∧ ∀ v, ZedV v → Box b v → (s.model p).K v → (s.model p).Returns v

theorem LowerTest.bounded (h : p.LowerTest b) : p.bounded := by
  refine ⟨-(b:ℤ),fun x hx => (Int.cast_le (R := ℝ*)).mp ?_⟩
  rw [Int.cast_neg,Int.cast_natCast,← eval_int]
  have hz := zvec_zed x
  exact h _ hz.std ((p.admissible_int x).mpr hx) (hz.linearStage b)

theorem safeTest (h : p.bounded) (b) : p.SafeTest b := by
  intro k s _ ha
  have hd := (s.grid_lower p ha h).noDrop (s.walls_integral p)
  exact ⟨hd.leading,fun _ hz _ => hd.lattice hz⟩

theorem safe_cone (h : ∀ b, p.SafeTest b) {k} (s : Slice n k)
    (ha : p.admissible s.o) : (s.model p).NoDrop := by
  obtain ⟨b,hb⟩ := s.tested.exists
  refine ⟨(h b s hb ha).1,?_⟩
  intro m hm hk
  obtain ⟨c,hc,hh⟩ := (s.tested.and hm.std.box).exists
  exact (h c s hc ha).2 _ hm hh hk

theorem lower_of_safe (h : ∀ b, p.SafeTest b) : ∃ b, p.LowerTest b := by
  by_contra! hn
  unfold LowerTest at hn
  push Not at hn
  choose u hu ha hl hp using hn
  obtain ⟨x,hx⟩ := of_std_trackV hu
  obtain ⟨k,s,y,he,hy,ho,hd⟩ := Slice.locate (LinearStage.limit hx hl)
    ((p.track_walls hx).mpr (Eventually.of_forall ha))
  have hh : Huge (-p.eval x) :=
    huge_omega.mono ((track_nat.le (p.track_eval hx).neg).mpr
      (Eventually.of_forall fun b => le_neg.mpr (hp b).le))
  apply (safe_cone h s ho).cost (s.walls_integral p) hy hd
  rwa [s.objective,he]

theorem linear_lower : p.bounded ↔ ∃ b, p.LowerTest b :=
  ⟨fun hb => lower_of_safe (safeTest hb),fun ⟨_,h⟩ => h.bounded⟩

theorem finite_escape : p.escapes ↔ ∃ b, ¬p.SafeTest b := by
  rw [p.escapes_iff,← not_forall]
  exact not_congr ⟨safeTest,fun h => linear_lower.mpr (lower_of_safe h)⟩

#print axioms linear_lower
#print axioms finite_escape
end Input
end CubicMin
