import CubicTrack

/-! A finite geometric filter. At radius b it inspects integral columns,
origins, moves and forms in boxes of radius b. The lattice values of
a single form in that box are determined by the gcd of its coefficients.
Return inequalities are ordinary real quantifier tests. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {ι : Type} {n k : ℕ} {p : Input n} {x : Space (Fin n)} {z : ℤ}
  {u : ℕ → Space (Fin n)}

def Box (b : ℕ) (x : Space ι) : Prop := ∀ i, |x i| ≤ (b : ℝ*)

theorem StdV.box [Fintype ι] {v : Space ι} (hv : StdV v) : ∀ᶠ b in along, Box b v :=
  hv.track.bound hv.lim

def Slice.Tested (s : Slice n k) (b : ℕ) : Prop :=
  k ≤ b ∧ Box b s.o ∧ ∀ j, Box b (s.M (unitV j))

theorem Slice.tested (s : Slice n k) : ∀ᶠ b in along, s.Tested b := by
  have hk : ∀ᶠ b in along, k ≤ b := by
    simpa using (Std.nat k).track.bound (Std.nat k).lim
  exact hk.and (s.origin.std.box.and (eventually_all.mpr
    fun j => (s.int (unitV_zed j)).std.box))

def Levels (b : ℕ) (y : Space (Fin k)) : Prop :=
  ∀ ⦃l : Form (Fin k)⦄, IntL l → (∀ j, |l (unitV j)| ≤ (b : ℝ*)) →
    |l y| ≤ (b : ℝ*) → ∃ v, ZedV v ∧ l v = l y

namespace Input

def Move (p : Input n) (x v : Space (Fin n)) : Prop :=
  p.admissible (x+v) →
    p.eval x ≤ p.eval (x+v) ∧ (p.eval x = p.eval (x+v) → measure x ≤ measure (x+v))

structure Stage (p : Input n) (z : ℤ) (b : ℕ) (x : Space (Fin n)) : Prop where
  feasible : p.admissible x
  cost : p.eval x ≤ (z : ℝ*)
  moves : ∀ ⦃v⦄, ZedV v → Box b v → p.Move x v
  slices : ∀ ⦃k⦄ (s : Slice n k), s.Tested b → ∀ ⦃y⦄, StdV y → s.atPoint y = x →
    Levels b y ∧ (p.admissible s.o → (s.model p).K y → (s.model p).Returns y)

theorem Candidate.stage (h : p.Candidate z x) (b : ℕ) : p.Stage z b x := by
  refine ⟨h.feasible,h.cost,fun _ hv _ => h.localMove hv,?_⟩
  intro k s _ y _ he
  exact ⟨fun _ hl _ hb => h.linear s he hl (Std.nat b |>.lim |>.of_abs_le hb),h.returns s he⟩

section
variable (hu : TrackV u x) (h : ∀ᶠ b in along, p.Stage z b (u b))
include hu h

theorem limit_preferred : p.Preferred x := by
  intro v hv ha
  have hv' := hu.add hv.std.track
  have ht := (p.track_walls hv').mp ha
  have hm : ∀ᶠ b in along, p.eval (u b) ≤ p.eval (u b + v) ∧
      (p.eval (u b) = p.eval (u b + v) → measure (u b) ≤ measure (u b + v)) := by
    filter_upwards [h,ht,hv.std.box] with b hb hb' hvb
    exact hb.moves hv hvb hb'
  refine ⟨((p.track_eval hu).le (p.track_eval hv')).mpr (hm.mono fun _ hn => hn.1),fun he => ?_⟩
  apply (hu.measure.le hv'.measure).mpr
  filter_upwards [hm,((p.track_eval hu).eq (p.track_eval hv')).mp he] with b hb hb'
  exact hb.2 hb'

theorem limit_linear : LinearCuts x := by
  intro k s y he l hl ht
  obtain ⟨v,hv⟩ := trackV y
  have h1 := ((s.onTrack hv).eq hu).mp he
  have hl' : ∀ᶠ (b : ℕ) in along, ∀ j, |l (unitV j)| ≤ (b : ℝ*) :=
    eventually_all.mpr fun j => (hl j).std.track.bound (hl j).std.lim
  have ht' := hl.rat.std.onTrack hv
  have he' : ∀ᶠ b in along, ∃ w, ZedV w ∧ l w = l (v b) := by
    filter_upwards [h,s.tested,h1,hl',ht'.bound ht] with b hb hs h2 h3 h4
    exact (hb.slices s hs (hv.std b) h2).1 hl h3 h4
  have hz : ∀ᶠ b in along, Zed (l (v b)) := by
    filter_upwards [he'] with b hb
    obtain ⟨w,hw,he⟩ := hb
    rw [← he];exact hl.eval hw
  obtain ⟨b,⟨w,hw,he⟩,he''⟩ := (he'.and (ht'.attains ht hz)).exists
  exact ⟨w,hw,he.trans he''⟩

theorem limit_returns : p.ReturnCuts x := by
  intro k s y he ha hy
  obtain ⟨v,hv⟩ := trackV y
  apply (s.model p).trackReturns hv
  filter_upwards [h,s.tested,((s.onTrack hv).eq hu).mp he, ((s.model p).trackK hv).mp hy]
    with b hb hs h1 h2
  exact (hb.slices s hs (hv.std b) h1).2 ha h2

theorem stage_limit : p.Candidate z x :=
  ⟨(p.track_walls hu).mpr (h.mono fun _ hb => hb.feasible),
   ((p.track_eval hu).le (Std.int z).track).mpr (h.mono fun _ hb => hb.cost),
   limit_linear hu h,limit_preferred hu h,limit_returns hu h⟩

end
end Input

#print axioms Input.stage_limit
end CubicMin
