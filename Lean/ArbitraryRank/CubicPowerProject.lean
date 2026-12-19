import CubicRealTorus

/-! Projection over the ignored directions produces a finite
disjunction of reduced systems on the same variable space. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}

namespace SignDomain.QuotientRows
open RCF
variable (q : d.QuotientRows)

def pullRow (r : PowerRow q.K) : PowerRow ι where
  I := r.I
  a := r.a
  l i := (r.l i).comp q.p
  alg := r.alg
  int i j := (r.int i).eval (q.integral (unitV_zed j))

def pull (s : PowerSystem q.K) : PowerSystem ι where
  J := s.J
  row j := q.pullRow (s.row j)
  strict := s.strict

theorem pull_pass (s : PowerSystem q.K) (x) : (q.pull s).Pass x ↔ s.Pass (q.p x) := Iff.rfl

theorem clean {p : Formula q.K} (n : NormalForm p) (k) : (q.pull (n.clause k)).Clean d := by
  refine ⟨n.full k,n.coeff k,?_,?_⟩
  · intro j i l h
    by_contra! he
    apply h
    apply n.distinct k j
    apply LinearMap.ext
    intro y
    obtain ⟨x,hx,rfl⟩ := q.onto y
    exact he x hx
  · intro j i x hx
    change ((n.clause k).row j).l i (q.p x) = 0
    rw [(q.ker x (d.incl hx)).mpr hx,map_zero]

end SignDomain.QuotientRows

namespace PowerSystem

def Projected (s : PowerSystem ι) (d : SignDomain M) : Prop :=
  ∃ x ∈ d.V, ZedV x ∧ ∃ y ∈ d.U, StdV y ∧ s.Pass (M x + y)

structure Reduction (d : SignDomain M) (P : Prop) where
  K : Type
  [finite : Fintype K]
  system : K → PowerSystem ι
  clean : ∀ k, (system k).Clean d
  spec : P ↔ ∃ k, (system k).Feasible d

attribute [instance] Reduction.finite

def Reduction.congr {P Q : Prop} (a : Reduction d P) (h : P ↔ Q) : Reduction d Q :=
  {a with spec := h.symm.trans a.spec}

open RCF

def reduce (R : Elimination) (hm : StdMap M) (s : PowerSystem ι) (d : SignDomain M) :
    Reduction d (s.Projected d) := by
  let q := Classical.choice d.quotientRows
  let p := q.project s
  let n := R.eliminate p.code
  refine ⟨n.K,fun k => q.pull (n.clause k),q.clean n,?_⟩
  have he (x) (hx : x ∈ d.V) (hz : ZedV x) :
      (∃ y ∈ d.U, StdV y ∧ s.Pass (M x + y)) ↔
        ∃ k, (q.pull (n.clause k)).Pass (M x) := by
    have hs := (q.integral.rat.std (hm hz.std)).exponentiate
    rw [← q.fiber_iff s (d.move hx) (hm hz.std),← p.spec _ hs,n.spec _ hs]
    exact exists_congr fun k => ((n.clause k).polynomial_exp _).trans (q.pull_pass _ _).symm
  constructor
  · rintro ⟨x,hx,hz,h⟩
    obtain ⟨k,hk⟩ := (he _ hx hz).mp h
    exact ⟨k,x,hx,hz,hk⟩
  · rintro ⟨k,x,hx,hz,hk⟩
    exact ⟨x,hx,hz,(he _ hx hz).mpr ⟨k,hk⟩⟩

#print axioms reduce
end PowerSystem
end CubicMin
