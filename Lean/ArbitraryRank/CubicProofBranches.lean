import CubicProofShift
import CubicProofEventually
import CubicProofSound

/-! Simultaneous completeness for the cancellation and leading branches of an infeasible clean system. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical
open PowerSystem Filter


variable {D : Dialect} {T : Rule} {m u v s a b : ℕ} {M : Op (Fin m)} {d : SignDomain M}
  {S : PowerSystem (Fin m)}

theorem drops (hm : LogEntries M) (h : LogEnvelope M) (hc : S.Clean d)
    (hn : ¬S.Feasible d) (ih : Down D T d) (hg : Grows T) (hv : plane m v = d.V)
    (j : S.J) (z : ℕ) :
    AtLarge T (fun c P => Cases D M P v c S (S.row j) z) := by
  unfold Cases
  refine AtLarge.every hg fun i => AtLarge.every hg fun k => AtLarge.guard fun hik =>
    AtLarge.every hg fun e => AtLarge.guard fun _ => ?_
  let l := hc.cut j ⟨(i,k),hik⟩
  have hl : IntL l.l := diff_int (S.row j) i k
  obtain ⟨w,hw⟩ := plane_all (l.domain h).big
  obtain ⟨B,hB⟩ := cert_exists v (weights_alg hm hl) (show Alg (values D z e) from D.alg _)
  unfold AtLarge
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop w] with c hc' hcw
  refine (send_of_cut (c := c) (a := values D z e) hm h hc hn ih hg l hv hw).weaken ?_
  exact fun _ hp => ⟨hB c hc',w,hcw,hp⟩

theorem tops (hl : LogEntries M) (h : LogEnvelope M) (hs : RealLogIndependence) (hc : S.Clean d)
    (hn : ¬S.Feasible d) (ih : Down D T d) (hg : Grows T) (hv : plane m v = d.V)
    (hu : plane m u = d.U) (b : ℕ) :
    BuildsProof T (fun P => Tops D P v u b S) := by
  unfold Tops
  refine BuildsProof.guard fun ht => BuildsProof.box hg b fun y hy _ =>
    BuildsProof.guard fun hyv => BuildsProof.guard fun hyu => ?_
  have hd : d.Direction y := ⟨hy.rat,hv ▸ hyv,hu ▸ hyu⟩
  exact ih _ (d.enlarge_lt h hd) v hv (S.leading y)
    (fun hp => hn (lift_projected h hs hl hc ht hd hp))

#print axioms drops
#print axioms tops
end CubicMin.Machine.Powers
