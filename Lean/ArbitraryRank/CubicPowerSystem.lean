import CubicPowerRow
import CubicSignDomain
import CubicPreference

/-! Simultaneous power tests. Each disjunct of a Boolean sign formula
can be written as a conjunction of strict signs and equalities. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

structure PowerSystem (ι : Type) [Fintype ι] where
  J : Type
  [finite : Fintype J]
  row : J → PowerRow ι
  strict : J → Bool

attribute [instance] PowerSystem.finite

namespace PowerSystem
variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}
  {x y v : Space ι} {s : PowerSystem ι}

def Pass (s : PowerSystem ι) (z : Space ι) : Prop :=
  ∀ j, if s.strict j then 0 < (s.row j).eval z else (s.row j).eval z = 0

def Feasible (s : PowerSystem ι) (d : SignDomain M) : Prop :=
  ∃ x ∈ d.V, ZedV x ∧ s.Pass (M x)

def Regular (s : PowerSystem ι) (z : Space ι) : Prop := ∀ j, (s.row j).Regular z

def Strict (s : PowerSystem ι) : Prop := ∀ j, s.strict j = true

def Avoids (s : PowerSystem ι) (U : Submodule ℝ* (Space ι)) : Prop :=
  ∀ j, (s.row j).Avoids U

structure Clean (s : PowerSystem ι) (d : SignDomain M) : Prop where
  full : ∀ j, Nonempty (s.row j).I
  coeff : ∀ j i, (s.row j).a i ≠ 0
  sep : ∀ j, (s.row j).Separated d.V
  avoid : s.Avoids d.U

def leading (s : PowerSystem ι) (v : Space ι) : PowerSystem ι where
  J := s.J
  row j := (s.row j).leading v
  strict _ := true

theorem leading_pass : (s.leading v).Pass x ↔ ∀ j, 0 < ((s.row j).leading v).eval x := by
  simp only [Pass,leading,ite_true]

theorem Avoids.leading {U} (h : s.Avoids U) (v) : (s.leading v).Avoids U := h

theorem Clean.strict (h : s.Clean d) (hp : s.Pass x) (hr : s.Regular x) : s.Strict := by
  intro j
  have ha := hp j
  split at ha
  · assumption
  · exact False.elim (hr j _ (Finset.univ_nonempty_iff.mpr (h.full j)) ha)

theorem avoid_add (h : s.Clean d) (hy : y ∈ d.U) (hp : s.Pass (M x)) :
    s.Pass (M (x+y)) := by
  intro j
  rw [map_add,(s.row j).avoid_add (h.avoid j) (d.ignore hy)]
  exact hp j

def Minimal (d : SignDomain M) (x : Space ι) : Prop :=
  ∀ y ∈ d.U, ZedV y → measure x ≤ measure (x+y)

theorem least (h : s.Clean d) (hs : s.Feasible d) :
    ∃ x ∈ d.V, ZedV x ∧ s.Pass (M x) ∧ Minimal d x := by
  classical
  have hn : ∃ n : ℕ, ∃ x ∈ d.V, ZedV x ∧ s.Pass (M x) ∧ measure x = n := by
    obtain ⟨x,hx,hz,hp⟩ := hs
    obtain ⟨n,he⟩ := measure_nat hz
    exact ⟨_,x,hx,hz,hp,he⟩
  obtain ⟨x,hx,hz,hp,he⟩ := Nat.find_spec hn
  refine ⟨x,hx,hz,hp,fun y hy hzy => ?_⟩
  obtain ⟨n,hh⟩ := measure_nat (hz.add hzy)
  rw [he,hh,Nat.cast_le]
  exact Nat.find_min' hn ⟨_,d.V.add_mem hx (d.incl hy),hz.add hzy,avoid_add h hy hp,hh⟩

#print axioms least
end PowerSystem
end CubicMin
