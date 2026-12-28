import Squares.Charts

/-!
A terminating procedure on any integer polynomial graph. There is no sign
assumption on the polynomial and its degree does not have to be two.
-/

namespace Squares.One.Search.Cost
open Polynomial Set Curve Sheet Cubic Squares.One.Lattice
variable {I : Type} [Fintype I] [DecidableEq I] (G : Input I)

omit [Fintype I] [DecidableEq I] in
theorem fails {R : Sheet.Region} (hne : R.Nonempty) (no : ¬Core G.base) (strict : Bool) :
    ¬Nice strict (domain I R) G.run := by
  obtain ⟨p,hp,ep⟩ := G.valid
  have eq : G.base = read p := by funext x t v; exact ep _
  rw [eq] at no
  obtain ⟨g,u,hg,hu,e⟩ := Cubic.split p hp
  have bad : ¬∀ v, u v = 0 := by
    intro h
    have hit : read p = g := by funext x t v; rw [e,h,add_zero]
    exact no (hit.symm ▸ hg)
  intro h
  obtain ⟨z,hz,lt⟩ := (pure_descent hg hu e bad hne).unbounded 0
  have t := h.1 z hz
  rw [ep] at t
  exact lt.not_ge t

def onRegion {R : Sheet.Region} (hne : R.Nonempty) (strict : Bool)
    (test : ∀ h : Core G.base, Seek (Clean strict (sheet h) R)) :
    Seek (Nice strict (domain I R) G.run) :=
  let _ := G.core
  if h : Core G.base then (test h).iff (G.clean_nice h strict R)
  else (Seek.check False).iff (by simp [G.fails hne h strict])

def graphSet (I : Type) (s : Curve) : Set (Var I → ℤ) :=
  {z | z .t = s (z .x)}

theorem graph_eq (I : Type) (s : Curve) :
    graphSet I s = domain I (Sheet.graph s.poly) := by
  ext z
  simp [graphSet,domain,Sheet.graph]

theorem graph_mem (I : Type) (s : Curve) : (graphSet I s).Nonempty := ⟨join 0 (s 0) 0,rfl⟩

def graph (s : Curve) : Method (graphSet I s) G where
  structural := by
    obtain ⟨p,hp,ep⟩ := G.valid
    have e : G.run = Cubic.value p := funext ep
    rw [e,graph_eq]
    exact Cubic.graph hp s.poly
  point z := inferInstanceAs (Decidable (z .t = s (z .x)))
  path v := (v .t).eqRay (s.subst (v .x))
  trial strict m :=
    let H := G - const m
    H.onRegion (R := {b | b.2 = s b.1}) ⟨(0,s 0),rfl⟩ strict
      (fun h => (H.testGraph h strict s).iff (by simp only [Sheet.graph,eval_poly]))

end Squares.One.Search.Cost
