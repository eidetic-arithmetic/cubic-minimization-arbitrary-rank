import CubicProofBracket
import CubicPowerGap

/-! A finite-direction test valid on an entire semialgebraic enclosure of the logarithm matrix. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical
open PowerSystem


variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}
  {V W : Submodule ℝ* (Space ι)} {s : PowerSystem ι} {b t : ℕ}
  {X : ι → ι → ℝ*} {x : Space ι}

def Short (W : Submodule ℝ* (Space ι)) (b : ℕ) (x : Space ι) :=
  ∀ y, ZedV y → Box b y → y ∈ W → measure x ≤ measure (x+y)

def Directions (X : ι → ι → ℝ*) (V W : Submodule ℝ* (Space ι))
    (s : PowerSystem ι) (b t : ℕ) :=
  0 < t ∧ ∀ x, StdV x → x ∈ V → Short W b x → ¬Box b x →
    ∀ Y, StdV Y → ∀ A, StdV A → Around t X Y A →
      ∃ v, ZedV v ∧ Box b v ∧ v ∈ V ∧ v ∉ W ∧ s.Gap v (lin A x) (margin b * gauge x)

theorem Directions.use (h : Directions X d.V d.U s b t)
    (hd : Displays X M) (hm : StdMap M) (hx : x ∈ d.V)
    (hz : ZedV x) (hmin : Minimal d x) (hb : ¬Box b x) :
    ∃ v, ZedV v ∧ Box b v ∧ d.Direction v ∧ s.Gap v (M x) (margin b * gauge x) := by
  obtain ⟨Y,hY,hy⟩ := hd.actual hm h.1
  obtain ⟨v,hz',hb',hv,hw,hg⟩ := h.2 x hz.std hx (fun _ z _ y => hmin _ y z) hb
    Y hY _ hm.mat hy
  rw [lin_mat] at hg
  exact ⟨v,hz',hb',⟨hz'.rat,hv,hw⟩,hg⟩

theorem directions_exist (hd : Displays X M) (hm : StdMap M) (h : LogEnvelope M)
    (d : SignDomain M) (s : PowerSystem ι) : ∃ b t, Directions X d.V d.U s b t := by
  obtain ⟨b,hb⟩ := cover d s (tight hm) h hm
  obtain ⟨t,ht,ha⟩ := hd.fits hm b
  refine ⟨b,t,ht,fun x hx hv hs hn Y _ A hA ha' => ?_⟩
  obtain ⟨v,hz,hb',hv',hg⟩ := hb x hx hv hs hn A hA (ha Y A ha')
  exact ⟨v,hz,hb',hv'.mem,hv'.out,hg⟩

#print axioms Directions.use
#print axioms directions_exist
end CubicMin.Machine.Powers
