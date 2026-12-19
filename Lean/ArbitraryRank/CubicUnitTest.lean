import CubicRadial
import CubicFrameStage

/-! The finite unit test of a chart. Only the sign table for integer
representatives of height at most b and a bounded number of frame
tests are needed at stage b. All other variables are real. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Cover.Group
open Filter
variable {ι β κ : Type} [Fintype ι] [Fintype β] {f : Marked ι} {c : Cover f β}
  {W : κ → Form ι} {D : FrameBook ι} {P : Space ι → Prop} {v : ℕ → Space ι}
  {a q x u : Space ι} (G : c.Group)

/-- The sign condition is queried only on the bounded integer box.
It is activated by the original point, before normalization. -/
def Accept (W : κ → Form ι) (b : ℕ) (x y : Space ι) : Prop :=
  Box b y → ZedV y ∧ ((∀ j, 0 < W j (c.lead x)) → G.Hit W y)

def Test (D : FrameBook ι) (W : κ → Form ι) (b : ℕ) (x : Space ι) : Prop :=
  ∀ ⦃r : Space β⦄, StdV r → (∀ i, 0 < r i) →
    ∃ g t, StdMap g ∧ StdV t ∧ c.Action g t ∧ Approx G.C r t ∧
      D.Retest G.gen b x (g x) ∧ G.Accept W b x (g x)

theorem test (hd : D.Lattice (fun x => f.time x = 1))
    (ht : f.time x = 1) (hx : ZedV x) (W : κ → Form ι) (b : ℕ) : G.Test D W b x := by
  intro r hr hp
  obtain ⟨g,h,t,hg,hh,hi,ht',ha,hc⟩ := G.cover hr hp
  have hz := G.lattice hg hx
  refine ⟨g,t,(G.valid hg).1.rat.std,ht',ha,hc,hd.retest hh (hi x) ?_ b,
    fun _ => ⟨hz,fun hw => ⟨h,hh,by rw [hi];exact hw⟩⟩⟩
  intro k hk
  exact ⟨(G.time hk _).trans ((ha.time _).trans ht),G.lattice hk hz⟩

theorem select (hv : TrackV v x) (h : ∀ᶠ b in along, G.Test D W b (v b))
    {r : Space β} (hr : ∀ i, 0 < r i) (hf : f.Real) :
    ∃ g t, ∃ w : ℕ → Space ι, TrackV w (g x) ∧ c.Action g t ∧ Fits r t ∧
      ∀ᶠ b in along, D.Retest G.gen b (v b) (w b) ∧ G.Accept W b (v b) (w b) := by
  obtain ⟨R,hR⟩ := trackV r
  let S := {p : Op ι × Space β // StdMap p.1 ∧ StdV p.2}
  have : Nonempty S := ⟨⟨(0,0),StdMap.zero,StdV.zero⟩⟩
  let Q := fun (b _ : ℕ) (p : S) => c.Action p.val.1 p.val.2 ∧ Approx G.C (R b) p.val.2 ∧
    D.Retest G.gen b (v b) (p.val.1 (v b)) ∧ G.Accept W b (v b) (p.val.1 (v b))
  have he (j) : ∀ᶠ b in along, ∃ p, Q b j p := by
    have hr' : ∀ᶠ b in along, ∀ i, 0 < R b i :=
      eventually_all.mpr fun i => (hR i).pos.mp (hr i)
    filter_upwards [h,hr'] with b hb hp
    obtain ⟨g,t,hg,ht,hh⟩ := hb (hR.std b) hp
    exact ⟨⟨(g,t),hg,ht⟩,hh⟩
  obtain ⟨_,p,-,hp⟩ := diagonal_select he
  obtain ⟨g,hg⟩ := of_std_trackOp (M := fun n => (p n).val.1) fun n => (p n).property.1
  obtain ⟨t,ht⟩ := of_std_trackV (u := fun n => (p n).val.2) fun n => (p n).property.2
  have ha := action_limit hf hg ht (hp.mono fun _ he => he.1)
  have hh := approx_limit (C := G.C) hR ht (hp.mono fun _ he => he.2.1)
  exact ⟨g,t,_,hg hv,ha,hh.fits hr ha.pos,hp.mono fun _ he => he.2.2⟩

variable [Fintype κ]

theorem recover (ha : f.Axis u) (hu : StdV u) (hh : Directions f P a)
    (hq : Depth f P q u) (hx : Tube f P x q) (hc : c.Full)
    (hf : Generic x) (hw : ∀ j, StdL (W j)) (hs : ∀ j, Huge (W j x))
    (hv : TrackV v x) (h : ∀ᶠ b in along, G.Test D W b (v b)) :
    ∃ y, ZedV y ∧ f.time y = f.time x ∧ f.B y y y = f.B x x x ∧ ∀ j, 0 < W j y := by
  obtain ⟨r,hr⟩ := c.targets hh ha hq hx.gen
  obtain ⟨g,t,w,hg,hact,ht,he⟩ := G.select hv h (r := r)
    (fun i => (hr i).huge.pos) ha.rat.real
  have ht' := FrameBook.trials (D := D) hf hv hg (G.tilts ha hq) (he.mono fun _ hb => hb.1)
  have hl := hact.bounded hc ha hu hh hq hx hr ht ht'
  have hb : ∀ᶠ b in along, ZedV (w b) ∧
      ((∀ j, 0 < W j (c.lead (v b))) → G.Hit W (w b)) :=
    (he.and (hg.bound hl)).mono fun _ he => he.1.2 he.2
  have hz : ZedV (g x) := fun i => ((hg i).hint (hb.mono fun _ he => he.1 i)).finite (hl i)
  have heq := (hg.eq hz.std.track).mp rfl
  have hpos : ∀ᶠ b in along, ∀ j, 0 < W j (c.lead (v b)) :=
    eventually_all.mpr fun j => ((hw j).onTrack (c.std_lead.onTrack hv)).pos.mp
      (hact.deep_lead ha hq.center hx.finite hl (hw j) (hs j)).pos
  obtain ⟨b,⟨hb,hb'⟩,hp⟩ := ((hb.and heq).and hpos).exists
  have hh' := hb.2 hp
  rw [hb'] at hh'
  obtain ⟨k,hk,hw'⟩ := G.lift ha hu hz.std hw hh'
  exact ⟨_,G.lattice hk hz,(G.time hk _).trans (hact.time _),
    (G.preserves hk ..).trans (hact.preserves ..),hw'⟩

#print axioms test
#print axioms recover
end CubicMin.Cover.Group
