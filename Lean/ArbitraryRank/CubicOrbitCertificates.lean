import CubicSignCertificates
import CubicUnitTest

/-! Replace a precomputed sign table by an increasing search for failures. The finite integer representative becomes constant before the one required refutation is used. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

namespace Powers
open Filter Galois Cover
variable {m : ℕ} {ι κ : Type} [Fintype ι] {f : Marked ι} {c : Cover f (Fin m)}
  {w L : ℕ} {x y : Space ι} {F : FrameBook ι}
  {s : Finset (Op ι)} {v : ℕ → Space ι}

def letters (p n : Fin m → Op ι) : Finset (Op ι) :=
  Finset.univ.image p ∪ Finset.univ.image n

namespace Refutations
variable (U : Refutations D)

def Test (F : FrameBook ι) (c : Cover f (Fin m)) (s : Finset (Op ι))
    (w L b : ℕ) (x : Space ι) : Prop :=
  ∀ ⦃r : Space (Fin m)⦄, StdV r → (∀ i, 0 < r i) →
    ∃ g t, StdMap g ∧ StdV t ∧ c.Action g t ∧ Approx L r t ∧
      F.Retest s b x (g x) ∧ (Box b (g x) → ZedV (g x) ∧ U.Allows c w b x (g x))

theorem test {Z} {p n : Fin m → Op ι}
    (h : HasBasis (array D m m w) L Z c p n)
    (hF : F.Lattice (fun x => f.time x = 1)) (ht : f.time x = 1) (hx : ZedV x) (b) :
    U.Test F c (letters p n) w L b x := by
  obtain ⟨a,rfl,rfl,ha⟩ := h.realize fun _ _ => D.alg _
  have hr : Rank (expTable a.M) L Z := by rw [show expTable a.M = _ from ha];exact h.1
  let G := group a hr
  intro r hs hp
  obtain ⟨g,u,t,hg,hu,hi,ht',ha',hc⟩ := G.cover hs hp
  have hz := G.lattice hg hx
  refine ⟨g,t,(G.valid hg).1.rat.std,ht',ha',hc,hF.retest hu (hi x) ?_ b,
    fun _ => ⟨hz,U.allows a ha hu (hi x) b⟩⟩
  intro k hk
  exact ⟨(G.time hk _).trans ((ha'.time _).trans ht),G.lattice hk hz⟩

variable {U}

theorem select (hv : TrackV v x) (h : ∀ᶠ b in along, U.Test F c s w L b (v b))
    {r : Space (Fin m)} (hr : ∀ i, 0 < r i) (hf : f.Real) :
    ∃ g t, ∃ u : ℕ → Space ι, TrackV u (g x) ∧ c.Action g t ∧ Fits r t ∧
      ∀ᶠ b in along, F.Retest s b (v b) (u b) ∧
        (Box b (u b) → ZedV (u b) ∧ U.Allows c w b (v b) (u b)) := by
  obtain ⟨R,hR⟩ := trackV r
  let S := {p : Op ι × Space (Fin m) // StdMap p.1 ∧ StdV p.2}
  have : Nonempty S := ⟨⟨(0,0),StdMap.zero,StdV.zero⟩⟩
  let Q := fun (b _ : ℕ) (p : S) => c.Action p.val.1 p.val.2 ∧ Approx L (R b) p.val.2 ∧
    F.Retest s b (v b) (p.val.1 (v b)) ∧ (Box b (p.val.1 (v b)) →
      ZedV (p.val.1 (v b)) ∧ U.Allows c w b (v b) (p.val.1 (v b)))
  have he (j) : ∀ᶠ b in along, ∃ p, Q b j p := by
    have hp : ∀ᶠ b in along, ∀ i, 0 < R b i :=
      eventually_all.mpr fun i => (hR i).pos.mp (hr i)
    filter_upwards [h,hp] with b hb hp
    obtain ⟨g,t,hg,ht,hh⟩ := hb (hR.std b) hp
    exact ⟨⟨(g,t),hg,ht⟩,hh⟩
  obtain ⟨_,p,-,hp⟩ := diagonal_select he
  obtain ⟨g,hg⟩ := of_std_trackOp (M := fun n => (p n).val.1) fun n => (p n).property.1
  obtain ⟨t,ht⟩ := of_std_trackV (u := fun n => (p n).val.2) fun n => (p n).property.2
  have ha := action_limit hf hg ht (hp.mono fun _ he => he.1)
  have hh := approx_limit (C := L) hR ht (hp.mono fun _ he => he.2.1)
  exact ⟨g,t,_,hg hv,ha,hh.fits hr ha.pos,hp.mono fun _ he => he.2.2⟩

variable [Fintype κ] {W : κ → Form ι} {P : Space ι → Prop} {a q u : Space ι}

theorem recover (B : c.UnitBasis) (ha' : B.bases = array D m m w)
    (he' : LogEnvelope (realOp B.M)) (ha : f.Axis u) (hu : StdV u)
    (hh : Directions f P a) (hq : Depth f P q u) (hx : Tube f P x q) (hc : c.Full)
    (hf : Generic x) (hw : ∀ j, AlgL (W j)) (hs : ∀ j, Huge (W j x))
    (hv : TrackV v x) (h : ∀ᶠ b in along, U.Test F c B.gen w L b (v b)) :
    ∃ y, ZedV y ∧ f.time y = f.time x ∧ f.B y y y = f.B x x x ∧ ∀ j, 0 < W j y := by
  obtain ⟨r,hr⟩ := c.targets hh ha hq hx.gen
  obtain ⟨g,t,z,hg,hact,ht,he⟩ := select hv h (r := r)
    (fun i => (hr i).huge.pos) ha.rat.real
  have ht' := FrameBook.trials (D := F) hf hv hg (B.group.tilts ha hq) (he.mono fun _ hb => hb.1)
  have hl := hact.bounded hc ha hu hh hq hx hr ht ht'
  have hb : ∀ᶠ b in along, ZedV (z b) ∧ U.Allows c w b (v b) (z b) :=
    (he.and (hg.bound hl)).mono fun _ he => he.1.2 he.2
  have hz : ZedV (g x) := fun i => ((hg i).hint (hb.mono fun _ he => he.1 i)).finite (hl i)
  have heq := (hg.eq hz.std.track).mp rfl
  have hpos : ∀ᶠ b in along, ∀ j, 0 < W j (c.lead (v b)) :=
    eventually_all.mpr fun j => ((hw j).std.onTrack (c.std_lead.onTrack hv)).pos.mp
      (hact.deep_lead ha hq.center hx.finite hl (hw j).std (hs j)).pos
  obtain ⟨d,hd⟩ := U.eventual_hit B ha' he' hw hz
  obtain ⟨b,⟨⟨hb,hb'⟩,hp⟩,hbd⟩ := (((hb.and heq).and hpos).and (eventually_nat d)).exists
  rw [hb'] at hb
  obtain ⟨k,hk,hw'⟩ := B.group.lift ha hu hz.std (fun j => (hw j).std) (hd b hbd _ hb.2 hp)
  exact ⟨_,B.group.lattice hk hz,(B.group.time hk _).trans (hact.time _),
    (B.group.preserves hk ..).trans (hact.preserves ..),hw'⟩

end Refutations
end Powers

#print axioms Powers.Refutations.test
#print axioms Powers.Refutations.recover
end CubicMin.Machine
