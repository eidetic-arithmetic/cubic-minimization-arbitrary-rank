import CubicSigns

/-! The ordinary uniform wall-or-distance cutoff. The conclusion gives the
bounded error in coordinates and a difference of two interior directions.
The bound is uniform on the entire real relaxation. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter Hyperreal ArchimedeanClass

variable {ι κ : Type} {f : ℕ → ℝ*} {x : ℝ*} {u : ℕ → Space ι} {v : Space ι}

theorem of_std_track (hf : ∀ n, Std (f n)) : ∃ x, Track f x :=
  ⟨_, hf, rfl⟩

theorem of_std_trackV (hu : ∀ n, StdV (u n)) : ∃ v, TrackV u v :=
  ⟨fun i => ofSeq (fun n => stdPart (u n i)), fun i => ⟨fun n => hu n i, rfl⟩⟩

theorem track_nat : Track (fun n : ℕ => (n : ℝ*)) ω := by
  have hc (n : ℕ) : ((n : ℝ) : ℝ*) = n := map_natCast coeRingHom _
  simpa only [hc, Hyperreal.omega] using Track.ofReal (fun n : ℕ => (n : ℝ))

theorem Track.bound (h : Track f x) (hl : Lim x) :
    ∀ᶠ n in along, |f n| ≤ (n : ℝ*) := by
  have hp := huge_omega hl.abs
  have hu := (h.le track_nat).mp ((le_abs_self _).trans hp.le)
  have hd := (h.neg.le track_nat).mp ((neg_le_abs _).trans hp.le)
  filter_upwards [hu,hd] with n ha hb
  exact abs_le.mpr ⟨neg_le.mp hb,ha⟩

theorem TrackV.bound [Fintype ι] (h : TrackV u v) (hl : LimV v) :
    ∀ᶠ n in along, ∀ i, |u n i| ≤ (n : ℝ*) :=
  eventually_all.mpr fun i => (h i).bound (hl i)

namespace Model
variable [Fintype ι] [Fintype κ] {p : Model ι κ} {y d q : Space ι} {a : ℝ*}

omit [Fintype κ] in
theorem trackOrth (p : Model ι κ) {u' : ℕ → Space ι} (hu : TrackV u v) (hu' : TrackV u' y)
    (h : p.Orth v y) : ∀ᶠ n in along, p.Orth (u n) (u' n) := by
  have hb : ∀ᶠ n in along, ∀ i, p.B (u n) (u' n) (unitV i) = 0 :=
    eventually_all.mpr fun i =>
      (p.realB.onTrack hu hu' (unitV_std i).track).zero.mp (h.1 _)
  filter_upwards [hb,(p.realA.onTrack hu hu').zero.mp h.2] with n hn hn'
  refine ⟨fun z => ?_,hn'⟩
  rw [Form.expand]
  exact Finset.sum_eq_zero fun i _ => by rw [hn, mul_zero]

theorem trackDir (p : Model ι κ) (hu : TrackV u v) (h : p.Dir v) :
    ∀ᶠ n in along, p.Dir (u n) :=
  ((p.trackK hu).mp h.1).and (p.trackOrth hu hu h.2)

omit [Fintype κ] in
theorem trackReturns (p : Model ι κ) (hu : TrackV u v)
    (h : ∀ᶠ n in along, p.Returns (u n)) : p.Returns v := by
  intro d hd hd'
  exact (p.trackg hd.track hu).nonneg.mpr (h.mono fun _ hn => hn hd hd')

/-- In the paper, q belongs to the span of the interior singular directions
because both d and d + q are interior singular directions. -/
def CloseToFlat (p : Model ι κ) (y : Space ι) (b : ℕ) : Prop :=
  ∃ d q, StdV d ∧ StdV q ∧ p.Inner d ∧ p.Dir d ∧ p.Inner (d + q) ∧ p.Dir (d + q) ∧
    ∀ i, |(y - q) i| ≤ (b : ℝ*)

theorem EndFlag.eventual (hu : TrackV u y) {z : Space ι} (h : p.EndFlag y d z) :
    ∀ᶠ n in along, p.CloseToFlat (u n) n := by
  obtain ⟨t,ht⟩ := trackV (y-z)
  have he : LimV (y - (y-z)) := by simpa using h.finite
  have ha := p.trackOrth ht h.real.track (h.agrees h.real h.dir h.dir.2)
  filter_upwards [p.trackDir ht h.shift, ha, (hu.sub ht).bound he] with n hn ha' hb
  refine ⟨d, t n, h.real, ht.std n, h.inside, h.dir, ?_, h.dir.add hn ha'.symm, hb⟩
  intro j
  rw [map_add]
  exact add_pos_of_pos_of_nonneg (h.inside j) (hn.1 j)

/-- Uniform cutoff in an arbitrary finite dimension. The quantifiers with
StdV run over real points, identified with the constant sequences. -/
theorem GridLower.uniform (h : p.GridLower) (hi : p.IntegralWalls) (ha : Std a) :
    ∃ b : ℕ, ∀ y, StdV y → (∀ j, (b : ℝ*) ≤ p.wall j y) →
      p.F y ≤ a → p.Returns y → p.CloseToFlat y b := by
  by_contra! hh
  choose u hu hw hf hg hbad using hh
  obtain ⟨y,ht⟩ := of_std_trackV hu
  have hd : p.Deep y := fun j => huge_omega.mono
    ((track_nat.le ((p.realW j).onTrack ht)).mpr (Eventually.of_forall fun n => hw n j))
  have he : p.F y ≤ a := ((p.trackF ht).le ha.track).mpr (Eventually.of_forall hf)
  have hr := p.trackReturns ht (Eventually.of_forall hg)
  obtain ⟨d,z,hz⟩ := Model.boundary (h.signs hi) hd hr ha.lim he
  obtain ⟨n,hn⟩ := (hz.eventual ht).exists
  exact hbad n hn

theorem GridLower.integer_cut (h : p.GridLower) (hi : p.IntegralWalls) (ha : Std a) :
    ∃ b : ℕ, ∀ y, ZedV y → (∀ j, (b : ℝ*) ≤ p.wall j y) →
      p.F y ≤ a → p.CloseToFlat y b := by
  obtain ⟨b,hb⟩ := h.uniform hi ha
  exact ⟨b, fun y hy hw he => hb y hy.std hw he
    (h.returns hi hy (fun j => (Nat.cast_nonneg b).trans (hw j)))⟩

#print axioms GridLower.uniform
#print axioms GridLower.integer_cut
end Model
end CubicMin
