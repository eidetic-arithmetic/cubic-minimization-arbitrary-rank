import Squares.MarginComplete
import Squares.SolveGraph

/-!
Executable minimization on a polynomial epigraph with eventual positive
quadratic growth. The program tries both sorts of certificates without
computing the normalized pencil or deciding its sign in advance.
-/

namespace Squares.One.Search.Cost
open Polynomial Set Curve Sheet Cubic
variable {I : Type} [Fintype I] [DecidableEq I] (G : Input I)

theorem epi_iff (h : Core G.base) (strict : Bool) (s : Curve) (hs : Tall s.poly) :
    G.Periodic h strict s ∨ G.Scaled h strict s ↔ Clean strict (sheet h) (epi s.poly) := by
  refine ⟨fun a => a.elim Periodic.clean Scaled.clean,fun c => ?_⟩
  obtain ⟨P,d,g⟩ := h.grid
  obtain ⟨T,e,grid,safe⟩ := g.normalize c.no_escape
  rcases safe.cube.eq_or_lt with ha | ha
  · obtain ⟨D,hD,j,t⟩ := step_exists grid safe ha.symm hs c
    exact Or.inl ⟨D,hD,j,c.slice t⟩
  obtain ⟨b,hb,Z,t⟩ := margin_exists grid safe ha hs
  exact Or.inr ⟨b,hb,Z,c.slice t⟩

def testEpi (h : Core G.base) (strict : Bool) (s : Curve) (hs : Tall s.poly) :
    Seek (Clean strict (sheet h) (epi s.poly)) :=
  ((G.periodic h strict s).either (G.scaled h strict s)).iff (G.epi_iff h strict s hs)

def epiSet (I : Type) (s : Curve) : Set (Var I → ℤ) :=
  {z | s (z .x) ≤ z .t}

theorem epi_eq (I : Type) (s : Curve) :
    epiSet I s = domain I (epi s.poly) := by
  ext z
  simp [epiSet,domain,epi]

theorem epi_mem (I : Type) (s : Curve) : (epiSet I s).Nonempty :=
  ⟨join 0 (s 0) 0,le_refl (s 0)⟩

def epigraph (s : Curve) (hs : Tall s.poly) : Method (epiSet I s) G where
  structural := by
    obtain ⟨p,hp,ep⟩ := G.valid
    have e : G.run = Cubic.value p := funext ep
    rw [e,epi_eq]
    exact Cubic.epigraph hp hs
  point z := inferInstanceAs (Decidable (s (z .x) ≤ z .t))
  path v := (s.subst (v .x)).le (v .t)
  trial strict m :=
    let H := G - const m
    H.onRegion (R := {b | s b.1 ≤ b.2}) ⟨(0,s 0),le_refl (s 0)⟩ strict
      (fun h => (H.testEpi h strict s hs).iff (by simp only [epi,eval_poly]))

def quadratic (a b c : ℤ) := k a * (var*var) + k b*var + k c

theorem quadratic_tall {a : ℤ} (ha : 0 < a) (b c : ℤ) :
    Tall (quadratic a b c).poly := by
  have e : (quadratic a b c).poly = C a * X^2 + C b * X + C c :=
    poly_ext fun x => by simp [quadratic,pow_two]
  rw [e]
  exact Tall.quadratic ha b c

def model (I : Type) (a b c : ℤ) (boundary : Bool) :=
  if boundary then graphSet I (quadratic a b c) else epiSet I (quadratic a b c)

theorem model_mem (I : Type) (a b c : ℤ) (boundary : Bool) :
    (model I a b c boundary).Nonempty := by
  cases boundary
  · exact epi_mem _ _
  exact graph_mem _ _

def oneSquare (a b c : ℤ) (ha : 0 < a) (boundary : Bool) :
    Method (model I a b c boundary) G :=
  match boundary with
  | true => G.graph (quadratic a b c)
  | false => G.epigraph (quadratic a b c) (quadratic_tall ha b c)

end Squares.One.Search.Cost
