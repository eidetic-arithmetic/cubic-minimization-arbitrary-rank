import CubicLeading

/-! Recurrence in the radial direction. Use the covering property at
successively smaller uniform requests. Divide the resulting leading
multipliers by the common expansion. After a single fixed inverse
word, the limiting ratios satisfy the required strict inequalities. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Cover
open Filter Hyperreal
variable {ι β κ : Type} {f : Marked ι} {c : Cover f β} {x u : Space ι}
  {r t : Space β} {g h : Op ι} {a : ℝ*} {W : κ → Form ι} [Fintype β]

theorem Action.ratio (hg : c.Action g t) (hh : c.Action h r) (hi : ∀ x, h (g x) = x)
    (x) (v : Space β) (ha : a ≠ 0) :
    c.weightsAt x (fun i => v i / (a * t i)) = a⁻¹ • c.weightsAt (h x) v := by
  rw [weightsAt_apply,weightsAt_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← hg.invert hh hi x i]
  rw [smul_smul,smul_smul]
  congr 1
  have hn := (hg.pos i).ne'
  field_simp

variable [Fintype ι] [Fintype κ]

theorem adjust (hx : StdV x) (hw : ∀ j, StdL (W j)) (hp : ∀ j, 0 < W j (c.lead x))
    {T : ℕ → Space β} {M H : ℕ → Op ι} {b : ℕ → ℝ*}
    (ht : TrackV T t) (hb : Track b a) (hb' : ∀ n, 0 < b n)
    (hg : ∀ n, c.Action (M n) (T n))
    (hh : ∀ n, ∃ r, c.Action (H n) r) (hi : ∀ n y, H n (M n y) = y)
    (hl : LimV (a • t)) (hn : ∀ i, shV (a • t) i ≠ 0) :
    ∃ m, ∀ j, 0 < W j (c.weightsAt (H m x) (shV (a • t))) := by
  let v := shV (a • t)
  change ∀ i, v i ≠ 0 at hn
  let y := fun i => v i / (a * t i)
  let Y := fun n i => v i / (b n * T n i)
  have hy : TrackV Y y := fun i => (hl.near.std i).track.div (hb.mul (ht i))
  have hr : NearV y (fun _ => 1) := by
    intro i
    have he : Near (a * t i) (v i) := hl.near i
    simpa only [div_self (hn i)] using he.std.near.div he (hn i)
  have hr' := (c.std_weightsAt hx).eval hr
  rw [uniform,one_smul] at hr'
  have hv : ∀ᶠ n in along, ∀ j, 0 < W j (c.weightsAt x (Y n)) :=
    eventually_all.mpr fun j =>
      ((hw j).onTrack ((c.std_weightsAt hx).onTrack hy)).pos.mp
        (((hw j).eval hr').pos (hp j))
  obtain ⟨m,hm⟩ := hv.exists
  obtain ⟨r,hr⟩ := hh m
  refine ⟨m,fun j => ?_⟩
  have h1 := hm j
  unfold Y at h1
  rw [(hg m).ratio hr (hi m) x v (hb' m).ne',
    map_smul,smul_eq_mul] at h1
  exact pos_of_mul_pos_right h1 (inv_pos.mpr (hb' m)).le

namespace Group
variable (G : c.Group)

/-- Only strict homogeneous inequalities on the real slots are
required by the arithmetic sign decision. -/
def Hit (W : κ → Form ι) (x : Space ι) : Prop :=
  ∃ g, Generated G.gen g ∧ ∀ j, 0 < W j (c.lead (g x))

theorem expand (ha : f.Axis u) (hu : StdV u) (hx : StdV x)
    (hw : ∀ j, StdL (W j)) (hp : ∀ j, 0 < W j (c.lead x)) :
    ∃ g, Generated G.gen g ∧ ∀ j, 0 < W j (g x) := by
  let b := fun n : ℕ => ((n : ℝ*) + 1)⁻¹
  let a := (ω+1)⁻¹
  have hb : Track b a := (track_nat.add Std.one.track).inv
  have hb' (n) : 0 < b n := inv_pos.mpr (by positivity)
  have hb0 : Tiny a := (huge_omega.add Lim.one).inv
  have hpa : 0 < a := inv_pos.mpr (huge_omega.add Lim.one).pos
  choose M H T hm hh hi ht hg hc using fun n => G.cover
    (r := fun _ => b n) (fun _ => hb.real n) (fun _ => hb' n)
  obtain ⟨g,hg'⟩ := of_std_trackOp fun n => (G.valid (hm n)).1.rat.std
  obtain ⟨t,ht'⟩ := of_std_trackV ht
  have hact := action_limit ha.rat.real hg' ht' (Eventually.of_forall hg)
  have hfit := (approx_limit (u := fun n _ => b n) (r := fun _ => a)
    (fun _ => hb) ht' (Eventually.of_forall hc)).fits (fun _ => hpa) hact.pos
  have hl : LimV (a • t) := fun i => (hfit i).1
  have hn (i) : shV (a • t) i ≠ 0 := by
    intro he
    have hz : Tiny (a*t i) := ⟨(hfit i).1,he⟩
    have h0 := hz.zero_mul (hfit i).2
    rw [mul_inv_cancel₀ (mul_pos hpa (hact.pos i)).ne'] at h0
    exact one_ne_zero (Std.one.near.eq h0)
  have hl' (i) : Lim (t i)⁻¹ := by
    have hv := hb0.lim.mul (hfit i).2
    rwa [mul_inv,← mul_assoc,mul_inv_cancel₀ hpa.ne',one_mul] at hv
  obtain ⟨m,hmm⟩ := adjust hx hw hp ht' hb hb' hg (H := H) (fun i => by
    obtain ⟨-,r,-,hr⟩ := G.valid (hh i)
    exact ⟨r,hr⟩) hi hl hn
  have hy := (G.valid (hh m)).1.rat.std hx
  have hv := hact.radial ha hu hl' hy hb0 hl.near
  have hh' : ∀ᶠ n in along, ∀ j, 0 < W j (M n (H m x)) := by
    apply eventually_all.mpr
    intro j
    apply ((hw j).onTrack (hg' hy.track)).pos.mp
    have hh' := ((hw j).eval hv).pos (hmm j)
    rw [map_smul,smul_eq_mul] at hh'
    exact pos_of_mul_pos_right hh' hpa.le
  obtain ⟨n,hn⟩ := hh'.exists
  exact ⟨_,(hm n).comp (hh m),hn⟩

theorem lift (ha : f.Axis u) (hu : StdV u) (hx : StdV x)
    (hw : ∀ j, StdL (W j)) (hh : G.Hit W x) :
    ∃ g, Generated G.gen g ∧ ∀ j, 0 < W j (g x) := by
  obtain ⟨g,hg,he⟩ := hh
  obtain ⟨h,hh,hn⟩ := G.expand ha hu ((G.valid hg).1.rat.std hx) hw he
  exact ⟨_,hh.comp hg,hn⟩

end Group
#print axioms Group.lift
end CubicMin.Cover
