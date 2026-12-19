import CubicProofProject
import CubicProofCombine
import CubicPowerCut

/-! Each translate on a cancellation fiber is handled in strictly smaller quotient dimension. The child cover is pointwise on its whole torus. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical
open PowerSystem


variable {D : Dialect} {T : Rule} {m w v c : ℕ} {M : Op (Fin m)} {d : SignDomain M}
  {s : PowerSystem (Fin m)} {a : ℝ*} {x : Space (Fin m)}

def Down (D : Dialect) (T : Rule) (d : SignDomain M) :=
  ∀ e : SignDomain M, e.degree < d.degree → CompleteAt D T e

theorem shifted (hm : LogEntries M) (h : LogEnvelope M) (hc : s.Clean d)
    (hn : ¬s.Feasible d) (ih : Down D T d) (k : Cut d) (hw : plane m w = (k.domain h).V)
    (hz : ZedV x) (hx : x ∈ d.V) :
    BuildsProof T (fun P => Routes D P w (fun y => s.polynomial (exponentiate (M x) * y))) := by
  let e := k.domain h
  have ht : ¬(s.shift (hm.alg hz)).Projected e := by
    intro hp
    have ha : (s.shift (hm.alg hz)).Avoids e.U := hc.avoid.shift _
    obtain ⟨u,hu,hzu,hp'⟩ := ha.projected.mp hp
    refine hn ⟨u+x,d.V.add_mem (d.cut_le _ hu) hx,hzu.add hz,?_⟩
    rw [map_add]
    exact (shift_pass _ _).mp hp'
  have hr := ih e (k.degree h) w hw _ ht
  refine BuildsProof.weaken hr fun P hp y hy hpart hsy => ?_
  obtain ⟨z,hz',hs,rfl⟩ := hpart
  refine hp _ hy ⟨z,hz',hs,rfl⟩ (((s.shift (hm.alg hz)).polynomial_exp _).mpr ?_)
  rw [shift_pass,add_comm,← s.polynomial_exp,exp_mul]
  exact hsy

theorem send_of_cut (hm : LogEntries M) (h : LogEnvelope M) (hc : s.Clean d)
    (hn : ¬s.Feasible d) (ih : Down D T d) (hg : Grows T) (k : Cut d)
    (hv : plane m v = d.V) (hw : plane m w = (k.domain h).V) :
    BuildsProof T (fun P => Send D M P v w c s k.l a) := by
  have ht (y) (hy : ZedV y) (_ : Box c y) (hyv : y ∈ plane m v) (he : k.l (M y) = 0) :
      y ∈ plane m w ∧ M y ∈ plane m w := by
    rw [hw]
    have hh : y ∈ (k.domain h).V := d.cut_mem (hv ▸ hyv) hy.rat he
    exact ⟨hh,(k.domain h).move hh⟩
  unfold Send
  refine BuildsProof.weaken (H := _) ?_ (fun P hp => ⟨ht,hp⟩)
  refine BuildsProof.box hg c ?_
  intro y hy _
  refine BuildsProof.guard fun hyv => BuildsProof.guard fun _ => ?_
  exact shifted hm h hc hn ih k hw hy (hv ▸ hyv)

#print axioms shifted
#print axioms send_of_cut
end CubicMin.Machine.Powers
