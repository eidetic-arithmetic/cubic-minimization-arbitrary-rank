import CubicLocalBox
import CubicPenaltyPencil

namespace CubicComponentHeight
open CubicDeformedBox CubicMomentRows CubicPenaltyPencil CubicLocalBox Metric Polynomial
open scoped Topology BigOperators
variable {n : ℕ}

def Equation (g q : Terms n) (z : ℝ) : Prop :=
  ∃ F : ℤ[X],F≠0 ∧ F.natDegree≤Fintype.card (I n) ∧
    (∀ k,|F.coeff k|≤gapCap g q) ∧ (F.map (Int.castRingHom ℝ)).IsRoot z

theorem component_root (g q : Terms n) (hg : ∀ s∈g,degree s.2≤3) (hq : ∀ s∈q,degree s.2≤3)
    (K : Set (V n)) (closed : IsClosed K) (a : V n) (ha : a∈box n ∩ K) (qa : eval q a=0)
    (nn : ∀ x∈box n ∩ K,0≤eval q x) (away : ∀ x∈box n ∩ K,eval q x=0 → x∈interior K)
    (best : ∀ v∈box n ∩ K,eval q v=0 → eval g a≤eval g v) : Equation g q (eval g a) := by
  obtain ⟨x,rel,lim⟩ := component_values g q K closed a ha qa nn away best
  exact critical_root g q hg hq x _ rel lim

/-- An isolated projection can still have an entire cube or variety of
points over it. Only the projection is required to be isolated. -/
theorem fiber_root {Y : Type*} [PseudoMetricSpace Y] (g q : Terms n)
    (hg : ∀ s∈g,degree s.2≤3) (hq : ∀ s∈q,degree s.2≤3) (nn : ∀ x∈box n,0≤eval q x)
    (π : V n → Y) (cont : Continuous π) (a : V n) (ha : a∈box n) (qa : eval q a=0)
    (rho : ℝ) (pos : 0 < rho) (isolated : ∀ x∈box n,eval q x=0 → π x∈closedBall (π a) rho → π x=π a)
    (best : ∀ v∈box n,eval q v=0 → π v=π a → eval g a≤eval g v) : Equation g q (eval g a) := by
  let K := π ⁻¹' closedBall (π a) rho
  apply component_root g q hg hq K (isClosed_closedBall.preimage cont) a ⟨ha,mem_closedBall_self pos.le⟩ qa
    (fun v hv => nn v hv.1)
  · intro v hv z
    have eq := isolated v hv.1 z hv.2
    have inside : π v∈ball (π a) rho := eq ▸ mem_ball_self pos
    exact mem_interior_iff_mem_nhds.mpr (cont.continuousAt (closedBall_mem_nhds_of_mem inside))
  · intro v hv z; exact best v hv.1 z (isolated v hv.1 z hv.2)

theorem gap (g q : Terms n) (z : ℝ) (eq : Equation g q z) (nz : z≠0) :
    1/((gapCap g q:ℝ)+1) < |z| := by
  obtain ⟨F,ne,deg,bd,root⟩ := eq
  have h := weight_nonneg g; have h' := weight_nonneg q
  exact CubicRootSeparation.small_root F ne _ (by unfold gapCap CubicPencilHeight.cap; positivity) bd z nz root

def coordinate (i : Fin n) : Terms n := [(1,axis i 1)]
theorem coordinate_eval (i : Fin n) (x : V n) : eval (coordinate i) x=x i := by simp [coordinate,CubicDeformedBox.eval,power_axis]
theorem coordinate_degree (i : Fin n) : ∀ s∈coordinate i,degree s.2≤3 := by
  intro s hs; obtain rfl := List.mem_singleton.mp hs; simp [degree_axis]

theorem isolated_coordinate (q : Terms n) (hq : ∀ s∈q,degree s.2≤3) (nn : ∀ x∈box n,0≤eval q x)
    (a : V n) (ha : a∈box n) (qa : eval q a=0) (rho : ℝ) (pos : 0 < rho)
    (isolated : ∀ x∈box n,eval q x=0 → x∈closedBall a rho → x=a) (i : Fin n) : Equation (coordinate i) q (a i) := by
  rw [←coordinate_eval i a]
  exact fiber_root (coordinate i) q (coordinate_degree i) hq nn id continuous_id a ha qa rho pos isolated
    (fun x _ _ eq => by rw [show x=a from eq])

end CubicComponentHeight
