import CubicLogBox
import CubicPowerRay

/-! The finite direction search stops. The successful test is robust
to an entire rational box of possible logarithm matrices, so its
coefficients do not include any logarithms. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.PowerSystem
open Filter Hyperreal
variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}
  {x v : Space ι} {s : PowerSystem ι} {B : Bracket M} {b : ℕ}

def Shorter (d : SignDomain M) (b : ℕ) (x : Space ι) : Prop :=
  ∀ y, ZedV y → Box b y → y ∈ d.U → measure x ≤ measure (x+y)

def Covers (d : SignDomain M) (s : PowerSystem ι) (B : Bracket M) (b : ℕ) : Prop :=
  ∀ x, StdV x → x ∈ d.V → Shorter d b x → ¬Box b x →
  ∀ A, StdV A → B.In b A →
    ∃ v, ZedV v ∧ Box b v ∧ d.Direction v ∧ s.Gap v (lin A x) (margin b * gauge x)

theorem Covers.use (h : Covers d s B b) (hs : StdMap M) (hx : StdV x)
    (hv : x ∈ d.V) (hm : Minimal d x) (hh : ¬Box b x) :
    ∃ v, ZedV v ∧ Box b v ∧ d.Direction v ∧ s.Gap v (M x) (margin b * gauge x) := by
  simpa only [lin_mat] using h x hx hv (fun y hz _ hy => hm y hy hz) hh _ hs.mat (B.close b)

theorem gap_limit {u : ℕ → Space ι} {f : ℕ → ℝ*} {c : ℝ*} (hu : TrackV u x)
    (hf : Track f c) (h : s.Gap v x c) : ∀ᶠ n in along, s.Gap v (u n) (f n) := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  by_cases he : (s.row j).l k v < (s.row j).l i v
  · have hi := ((s.row j).int i).rat.std.onTrack hu
    have hk := ((s.row j).int k).rat.std.onTrack hu
    exact ((hk.le (hi.sub hf)).mp (h j i k he)).mono fun _ hn _ => hn
  · exact Eventually.of_forall fun _ h' => (he h').elim

theorem cover (d : SignDomain M) (s : PowerSystem ι) (B : Bracket M)
    (h : LogEnvelope M) (hm : StdMap M) : ∃ b, Covers d s B b := by
  by_contra! hn
  unfold Covers at hn
  push Not at hn
  choose u hu hv hp hb X hX hi hgap using hn
  obtain ⟨x,hx⟩ := of_std_trackV hu
  obtain ⟨A,hA⟩ := of_std_trackV hX
  have h₁ : Minimal d x := by
    intro y hy hz
    apply (hx.measure.le (hx.add hz.std.track).measure).mpr
    exact hz.std.box.mono fun b hh => hp b y hz hh hy
  have h₂ : ¬LimV x := by
    intro hl
    obtain ⟨n,hb'⟩ := (hx.bound hl).exists
    exact hb n hb'
  have h₃ : x ∈ d.V := (d.big.track hx).mpr (Eventually.of_forall hv)
  have h₄ : NearV (mat (lin A)) (mat M) := by
    rw [mat_lin]
    exact B.limit hA hi hm
  obtain ⟨v,hz,hd,he⟩ := s.direction_limit h hm h₄ h₃ h₁ h₂ (huge_omega.add Lim.one).inv
  have hg := gap_limit (hA.lin hx) (margin_track.mul hx.gauge) he
  obtain ⟨n,hb',hh⟩ := (hz.std.box.and hg).exists
  exact hgap n v hz hb' hd hh

#print axioms cover
end CubicMin.PowerSystem
