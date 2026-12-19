import CubicProofRoute
import CubicRealEliminate
import CubicPowerProject

/-! Extend a refutation of every clean disjunct to a pointwise cover of the original system on the full positive torus. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical
open PowerSystem


variable {D : Dialect} {T : Rule} {m v : ℕ} {M : Op (Fin m)} {d : SignDomain M}

def Derivable (D : Dialect) (T : Rule) (v : ℕ) (s : PowerSystem (Fin m)) :=
  BuildsProof T (fun P => Routes D P v s.polynomial)

def CompleteAt (D : Dialect) (T : Rule) (d : SignDomain M) :=
  ∀ v, plane m v = d.V → ∀ s : PowerSystem (Fin m), ¬s.Projected d → Derivable D T v s

theorem project_rule (ht : Grows T) (hm : StdMap M)
    (hc : ∀ v, plane m v = d.V → ∀ s : PowerSystem (Fin m), s.Clean d → ¬s.Feasible d →
      Derivable D T v s) : CompleteAt D T d := by
  intro v hv s hn
  let q := Classical.choice d.quotientRows
  let p := q.project s
  let n := RealQE.elimination.eliminate p.code
  let u := fun k => q.pull (n.clause k)
  have he (z : Space (Fin m)) (hz : z ∈ d.V) (hs : StdV z) :
      (∃ y ∈ d.U, StdV y ∧ s.Pass (z+y)) ↔ ∃ k, (u k).Pass z := by
    have hq := (q.integral.rat.std hs).exponentiate
    rw [← q.fiber_iff s hz hs,← p.spec _ hq,n.spec _ hq]
    exact exists_congr fun k => ((n.clause k).polynomial_exp _).trans (q.pull_pass _ _).symm
  have ha (k) : ¬(u k).Feasible d := by
    rintro ⟨x,hx,hz,hp⟩
    exact hn ⟨x,hx,hz,(he _ (d.move hx) (hm hz.std)).mpr ⟨k,hp⟩⟩
  have hh := BuildsProof.every (G := fun P k => Routes D P v (u k).polynomial)
    ht (fun k => hc v hv _ (q.clean n k) (ha k))
  refine hh.weaken fun P hp y hy hpart hsy => ?_
  obtain ⟨z,hz,hs,rfl⟩ := hpart
  have hvz : z ∈ d.V := hv ▸ hz
  obtain ⟨k,hk⟩ := (he z hvz hs).mp ⟨0,d.U.zero_mem,StdV.zero,by
    rw [add_zero]
    exact (s.polynomial_exp _).mp hsy⟩
  exact hp k _ hy ⟨z,hz,hs,rfl⟩ (((u k).polynomial_exp _).mpr hk)

#print axioms project_rule
end CubicMin.Machine.Powers
