import CubicCandidate

/-! Ordinary scalar, vector and affine tests along a representing
sequence. All exact equalities used here are in the ultrapower. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {ι : Type} {n k : ℕ} {f : ℕ → ℝ*} {a : ℝ*}
  {u v : ℕ → Space ι} {x y : Space ι}

theorem Track.hint (h : Track f a) (hz : ∀ᶠ i in along, Zed (f i)) : HInt a := by
  classical
  let g := fun i => if Zed (f i) then f i else 0
  have hg (i) : Zed (g i) := by
    dsimp [g];split
    · assumption
    · exact Zed.zero
  obtain ⟨b,hb⟩ := of_std_track (fun i => (hg i).std)
  have he : b = a := (hb.eq h).mpr (hz.mono fun i hi => by simp [g,hi])
  exact he ▸ (show HInt b from ⟨_,hb,hg⟩)

theorem Track.attains (h : Track f a) (hl : Lim a) (hz : ∀ᶠ i in along, Zed (f i)) :
    ∀ᶠ i in along, f i = a :=
  (h.eq (h.hint hz |>.finite hl).std.track).mp rfl

theorem TrackV.eq [Fintype ι] (h : TrackV u x) (hv : TrackV v y) :
    x = y ↔ ∀ᶠ i in along, u i = v i := by
  constructor
  · intro he
    have ht := eventually_all.mpr fun j => ((h j).eq (hv j)).mp (congrFun he j)
    exact ht.mono fun _ hh => funext hh
  · intro ht
    exact funext fun j => ((h j).eq (hv j)).mpr (ht.mono fun _ he => congrFun he j)

theorem TrackV.measure [Fintype ι] (h : TrackV u x) :
    Track (fun i => CubicMin.measure (u i)) (CubicMin.measure x) := by
  simp only [CubicMin.measure,sq]
  exact Track.sum (u := fun i j => u i j * u i j) fun j _ => (h j).mul (h j)

theorem TrackV.aff (h : TrackV u x) :
    TrackV (fun i => CubicMin.aff (u i)) (CubicMin.aff x) := by
  rintro (_|j)
  · exact Std.one.track
  · exact h j

theorem Slice.onTrack (s : Slice n k) {v : ℕ → Space (Fin k)} {y : Space (Fin k)}
    (h : TrackV v y) : TrackV (fun i => s.atPoint (v i)) (s.atPoint y) :=
  s.origin.std.track.add (s.int.rat.std.onTrack h)

namespace Input
variable (p : Input n) {v : ℕ → Space (Fin n)} {y : Space (Fin n)}

theorem track_eval (h : TrackV v y) : Track (fun i => p.eval (v i)) (p.eval y) :=
  p.tensor_rat.real.2.onTrack h.aff h.aff h.aff

theorem track_walls (h : TrackV v y) :
    p.admissible y ↔ ∀ᶠ i in along, p.admissible (v i) := by
  have hh (w : Wall n) : Track (fun i => w.atPoint (v i)) (w.atPoint y) :=
    (Std.int _).track.add (w.integral.rat.std.onTrack h)
  constructor
  · intro ha
    have he : ∀ᶠ i in along, ∀ j : Fin p.walls.length, 0 ≤ (p.walls.get j).atPoint (v i) :=
      eventually_all.mpr fun j => (hh _).nonneg.mp (ha _ (p.walls.get_mem j))
    filter_upwards [he] with i hi w hw
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
    exact hi j
  · intro ha w hw
    exact (hh w).nonneg.mpr (ha.mono fun _ he => he _ hw)

end Input
end CubicMin
