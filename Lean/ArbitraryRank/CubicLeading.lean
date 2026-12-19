import CubicActionTrack

/-! The leading part controls all walls of a deep chart. For the
converse, an expanding symmetry sends the two transverse slots
to bounded vectors and fixes the remainder. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι β : Type} {f : Marked ι} {c : Cover f β} {x q u : Space ι}
  {t r : Space β} {g h : Op ι} {a : ℝ*} {l : Form ι}

theorem LimV.sum {s : Finset β} {v : β → Space ι} (h : ∀ i ∈ s, LimV (v i)) :
    LimV (∑ i ∈ s, v i) := by
  intro j
  rw [Finset.sum_apply]
  exact Lim.sum fun i hi => h i hi j

namespace Cover
variable [Fintype β]

def lead (c : Cover f β) : Op ι := ∑ i, (c.d i).A

def weightsAt (c : Cover f β) (x : Space ι) : MapV β ι := emit fun i => (c.d i).A x

theorem lead_apply (c : Cover f β) (x) : c.lead x = ∑ i, (c.d i).A x := LinearMap.sum_apply ..

theorem weightsAt_apply (c : Cover f β) (x r) :
    c.weightsAt x r = ∑ i, r i • (c.d i).A x := emit_apply ..

theorem uniform (c : Cover f β) (x a) : c.weightsAt x (fun _ => a) = a • c.lead x := by
  rw [weightsAt_apply,lead_apply,Finset.smul_sum]

theorem split (c : Cover f β) (x) :
    x - c.lead x = c.rest x + ∑ i, (c.d i).Y x := by
  simp only [lead_apply,rest_apply,Split.block_apply,Finset.sum_add_distrib]
  abel

theorem Action.lead (hg : c.Action g t) (x) : c.lead (g x) = c.weightsAt x t := by
  simp only [lead_apply,weightsAt_apply,hg.high']

theorem Action.invert (hg : c.Action g t) (hh : c.Action h r) (hi : ∀ x, h (g x) = x)
    (x i) : t i • (c.d i).A (h x) = (c.d i).A x := by
  have hc (y) : (c.d i).A (h y) = h ((c.d i).A y) := (hh.high' i y).trans (hh.high i y).symm
  rw [hc,← map_smul,← hg.high',← hc,hi]

variable [Fintype ι]

theorem std_lead (c : Cover f β) : StdMap c.lead := by
  intro x hx
  rw [lead_apply]
  exact StdV.sum fun i _ => (c.real i).1 hx

theorem std_weightsAt (c : Cover f β) (hx : StdV x) : StdMap (c.weightsAt x) := by
  intro t ht
  rw [weightsAt_apply]
  exact StdV.sum fun i _ => ((c.real i).1 hx).smul (ht i)

theorem Action.deep_lead (hg : c.Action g t) (ha : f.Axis u) (hq : f.Null u q)
    (hx : LimV (x-q)) (hb : LimV (g x)) (hl : StdL l) (he : Huge (l x)) :
    Huge (l (c.lead x)) := by
  have hh : LimV (x - c.lead x) := by
    rw [c.split,← hg.right]
    refine ((show StdMap c.rest from (c.alg_piece none).std).eval hb.near).lim.add
      (LimV.sum fun i _ => ?_)
    simpa only [map_sub,ha.transverse (c.sep i) hq,sub_zero] using
      ((c.real i).2.eval hx.near).lim
  simpa only [map_sub,sub_sub_cancel] using he.sub (hl.eval hh.near).lim

theorem Action.lower_limited (hg : c.Action g t) (ha : f.Axis u) (hu : StdV u)
    (ht : ∀ i, Lim (t i)⁻¹) (hx : LimV x) : LimV (g x - c.lead (g x)) := by
  rw [c.split,hg.right]
  refine ((show StdMap c.rest from (c.alg_piece none).std).eval hx.near).lim.add
    (LimV.sum fun i _ => ha.limited hu (c.sep i) (c.real i) ?_)
  have hy := (c.real i).2.eval hx.near
  have hh := (ht i).mul (ha.rat.real.2.eval hu.near hy hy).lim
  rw [← hg.conformal ha i,inv_mul_cancel_left₀ (hg.pos i).ne'] at hh
  exact hh

theorem Action.radial (hg : c.Action g t) (ha : f.Axis u) (hu : StdV u)
    (ht : ∀ i, Lim (t i)⁻¹) (hx : StdV x) (hs : Tiny a) (he : NearV (a • t) r) :
    NearV (a • g x) (c.weightsAt x r) := by
  have h1 := ((hg.lower_limited ha hu ht hx.lim).near.smul hs)
  have h2 := (c.std_weightsAt hx).eval he
  rw [map_smul,← hg.lead] at h2
  simpa only [smul_sub,sub_add_cancel,zero_smul,zero_add] using h1.add h2

end Cover
#print axioms Cover.Action.radial
end CubicMin
