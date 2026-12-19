import CubicBoundary
import CubicRecurrence

/-! Signs forced by lower boundedness on the integer points of the cone.
No algebraicity is required of the objective. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Model
open Filter
variable {ι κ : Type} {p : Model ι κ} {m x y z d e : Space ι} {t b : ℝ*}

/-- The chart has a feasible lattice base at the origin. -/
def GridLower (p : Model ι κ) : Prop :=
  ∃ b, Std b ∧ ∀ ⦃m : Space ι⦄, ZedV m → p.K m → b ≤ p.F m

def IntegralWalls [Fintype ι] (p : Model ι κ) : Prop := ∀ j, IntL (p.wall j)

theorem K.returns [Fintype ι] (hx : p.K x) (hi : p.IntegralWalls) :
    ∃ t : ℝ*, ∃ m : Space ι, Huge t ∧ HIntV m ∧ p.K m ∧ TinyV (m - t • x) := by
  obtain ⟨t,m,ht,-,hm,he⟩ := recurrence x
  exact ⟨t, m, ht, hm, fun j => return_wall ht hm he (hi j) (hx j), he⟩

theorem expand_F (p : Model ι κ) (e x : Space ι) (t : ℝ*) :
    p.F (e + t • x) = p.F e + t * p.g x e + t^2 * (p.H e x + p.Q x) + t^3 * p.C x := by
  rw [F, C_move, Q_move, map_add, map_smul, smul_eq_mul, F, g]
  ring

theorem cubic_div (p : Model ι κ) (e x : Space ι) (b : ℝ*) (ht : t ≠ 0) :
    t⁻¹ ^ 3 * (p.F (e + t • x) - b) = p.C x + t⁻¹ * (p.H e x + p.Q x)
      + t⁻¹ ^ 2 * p.g x e + t⁻¹ ^ 3 * (p.F e - b) := by
  rw [expand_F]
  field_simp
  ring

theorem quad_div (p : Model ι κ) (e : Space ι) (b : ℝ*) (ht : t ≠ 0) (hx : p.C x = 0) :
    t⁻¹ ^ 2 * (p.F (e + t • x) - b) =
      p.H e x + p.Q x + t⁻¹ * p.g x e + t⁻¹ ^ 2 * (p.F e - b) := by
  rw [expand_F, hx]
  field_simp
  ring

theorem cross_div (p : Model ι κ) (d e : Space ι) (ht : t ≠ 0) (hx : p.H d x = 0) :
    t⁻¹ * p.g d (e + t • x) = 6 * p.B d e x + p.J d x + t⁻¹ * p.g d e := by
  rw [g, H_move, J_move, hx, g]
  field_simp
  ring

variable [Fintype ι]
variable {u v : ℕ → Space ι} {a : Space ι}

theorem nearg (p : Model ι κ) (hd : NearV d a) (hx : NearV x y) :
    Near (p.g d x) (p.g a y) :=
  ((p.nearH hd hx).add (p.nearJ hd hx)).add (p.realL.eval hd)

theorem trackC (p : Model ι κ) (hu : TrackV u x) :
    Track (fun n => p.C (u n)) (p.C x) := p.realB.onTrack hu hu hu
theorem trackQ (p : Model ι κ) (hu : TrackV u x) :
    Track (fun n => p.Q (u n)) (p.Q x) := p.realA.onTrack hu hu
theorem trackF (p : Model ι κ) (hu : TrackV u x) :
    Track (fun n => p.F (u n)) (p.F x) :=
  (((p.trackC hu).add (p.trackQ hu)).add (p.realL.onTrack hu)).add p.realc.track
theorem trackg (p : Model ι κ) (hv : TrackV v d) (hu : TrackV u x) :
    Track (fun n => p.g (v n) (u n)) (p.g d x) :=
  ((((Std.ofNat 3).track.mul (p.realB.onTrack hv hu hu)).add
    ((Std.ofNat 2).track.mul (p.realA.onTrack hv hu))).add (p.realL.onTrack hv))

theorem trackK [Fintype κ] (p : Model ι κ) (hu : TrackV u x) :
    p.K x ↔ ∀ᶠ n in along, p.K (u n) := by
  unfold K
  rw [eventually_all]
  exact forall_congr' fun j => ((p.realW j).onTrack hu).nonneg

variable [Fintype κ]

theorem GridLower.star (h : p.GridLower) :
    ∃ b, Std b ∧ ∀ ⦃m : Space ι⦄, HIntV m → p.K m → b ≤ p.F m := by
  obtain ⟨b,hb,h⟩ := h
  refine ⟨b,hb,?_⟩
  intro m hm hk
  obtain ⟨u,hu,hu'⟩ := hm.track
  apply (hb.track.le (p.trackF hu)).mpr
  filter_upwards [(p.trackK hu).mp hk] with n hn
  exact h (hu' n) hn

theorem GridLower.leading_std (h : p.GridLower) (hi : p.IntegralWalls) (hx : StdV x)
    (hK : p.K x) : 0 ≤ p.C x ∧ (p.C x = 0 → 0 ≤ p.Q x) := by
  obtain ⟨b,hb,h0⟩ := h.star
  obtain ⟨t,m,ht,hm,hk,he⟩ := hK.returns hi
  have hp := ht.pos
  let e := m - t • x
  have hh : 0 ≤ p.F (e + t • x) - b := by
    simpa [e] using sub_nonneg.mpr (h0 hm hk)
  have hL : Lim (p.F e - b) := (p.nearF he).lim.sub hb.lim
  have hG : Lim (p.g x e) := (p.nearg hx.near he).lim
  have ht2 : Tiny (t⁻¹ ^ 2) := by simpa using ht.inv.pow 2
  have ht3 : Tiny (t⁻¹ ^ 3) := by simpa using ht.inv.pow 3
  have hQ : Near (p.H e x + p.Q x) (p.Q x) := by
    simpa only [show p.H 0 x = 0 by simp [H], zero_add] using (p.nearH he hx.near).add (p.nearQ hx.near)
  constructor
  · have hn := mul_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) 3) hh
    rw [cubic_div p e x b hp.ne'] at hn
    simpa only [add_zero] using ((((p.nearC hx.near).add
      (ht.inv.zero_mul hQ.lim)).add (ht2.zero_mul hG)).add (ht3.zero_mul hL)).nonneg hn
  · intro hc
    have hn := mul_nonneg (sq_nonneg t⁻¹) hh
    rw [quad_div p e b hp.ne' hc] at hn
    simpa only [add_zero] using ((hQ.add (ht.inv.zero_mul hG)).add (ht2.zero_mul hL)).nonneg hn

theorem GridLower.leading (h : p.GridLower) (hi : p.IntegralWalls)
    (hK : p.K x) : 0 ≤ p.C x ∧ (p.C x = 0 → 0 ≤ p.Q x) := by
  obtain ⟨u,hu⟩ := trackV x
  constructor
  · apply (p.trackC hu).nonneg.mpr
    filter_upwards [(p.trackK hu).mp hK] with n hn
    exact (h.leading_std hi (hu.std n) hn).1
  · intro hc
    apply (p.trackQ hu).nonneg.mpr
    filter_upwards [(p.trackK hu).mp hK, (p.trackC hu).zero.mp hc] with n hn hn'
    exact (h.leading_std hi (hu.std n) hn).2 hn'

theorem GridLower.returns (h : p.GridLower) (hi : p.IntegralWalls) (hy : ZedV y)
    (hK : p.K y) : p.Returns y := by
  intro d hd hd'
  obtain ⟨b,hb,h0⟩ := h.star
  obtain ⟨t,m,ht,hm,hk,he⟩ := hd'.1.returns hi
  let u := y + (m - t • d)
  have hu : NearV u y := by simpa [u] using hy.std.near.add he
  have hh : b ≤ p.F (u + t • d) := by
    rw [show u + t • d = y + m by dsimp [u]; rw [add_assoc, sub_add_cancel]]
    exact h0 (hy.hint.add hm) (hK.add hk)
  rw [hd'.2.F_move] at hh
  have hn := (inv_mul_le_iff₀ ht.pos).mpr (sub_le_iff_le_add'.mpr hh)
  exact (ht.inv.zero_mul (hb.lim.sub (p.nearF hu).lim)).le (p.nearg hd.near hu) hn

theorem GridLower.returns_star (h : p.GridLower) (hi : p.IntegralWalls) (hy : HIntV y)
    (hK : p.K y) : p.Returns y := by
  intro d hd hd'
  obtain ⟨u,hu,hu'⟩ := hy.track
  apply (p.trackg hd.track hu).nonneg.mpr
  filter_upwards [(p.trackK hu).mp hK] with n hn
  exact h.returns hi (hu' n) hn hd hd'

theorem GridLower.cross (h : p.GridLower) (hi : p.IntegralWalls) (hd : StdV d)
    (hd' : p.Dir d) (hx : StdV x) (hk : p.K x) (hz : p.H d x = 0) : 0 ≤ p.J d x := by
  obtain ⟨t,m,ht,hm,hk',he⟩ := hk.returns hi
  let e := m - t • x
  have hn : 0 ≤ p.g d (e + t • x) := by
    simpa [e] using h.returns_star hi hm hk' hd hd'
  have hh := mul_nonneg (inv_nonneg.mpr ht.pos.le) hn
  rw [cross_div p d e ht.pos.ne' hz] at hh
  have hB := (Std.ofNat 6).near.mul (p.realB.eval hd.near he hx.near)
  simpa using ((hB.add (p.nearJ hd.near hx.near)).add
    (ht.inv.zero_mul (p.nearg hd.near he).lim)).nonneg hh

theorem GridLower.signs (h : p.GridLower) (hi : p.IntegralWalls) : p.Signs where
  cubic _ hk := (h.leading hi hk).1
  quad _ hk := (h.leading hi hk).2
  cross _ hd hd' _ hx := h.cross hi hd hd' hx
  hess d _ hd x hx := by
    by_contra! hz
    let t := -((p.C x + 1) / p.H d x)
    have ht : 0 ≤ t := neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos
      (add_nonneg (h.leading hi hx).1 zero_le_one) hz.le)
    have hc := (h.leading hi (hx.add (hd.1.smul ht))).1
    rw [hd.2.C_move, show t * p.H d x = -(p.C x + 1) by dsimp [t]; rw [neg_mul, div_mul_cancel₀ _ hz.ne]] at hc
    linarith only [hc]

theorem GridLower.boundary (h : p.GridLower) (hi : p.IntegralWalls)
    (hy : HIntV y) (hd : p.Deep y) (hb : Lim b) (he : p.F y ≤ b) :
    ∃ d z, p.EndFlag y d z :=
  Model.boundary (h.signs hi) hd (h.returns_star hi hy hd.inner.K) hb he

#print axioms GridLower.boundary
end CubicMin.Model
