import CubicQLift

/-! Substitution of a uniformly addressable family into an arbitrary code, with no well-formedness assumption. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

def Coords (A : Zone) (w : A → Input) : Prop :=
  ∀ ⦃B : Zone⦄ (j : Wire B A) (i : B → ℕ), Seen B i →
    Expr B fun p => w (j p) (i p)

namespace Coords
variable {w : A → Input}

theorem current : Coords A A.env := by
  intro B j i hi
  exact (Expr.input hi).congr fun p => by rw [j.env]

theorem pull (h : Coords A w) (j : Wire B A) : Coords B (fun p => w (j p)) :=
  fun ⦃_⦄ k => h (j.next k)

theorem lift (h : Coords A w) : Coords (above A) (fun p => w p.1) := by
  intro B j i hi
  let T : Zone := ⟨B.α,B.data,fun p => A.env (j p).1⟩
  let k : Wire T A := ⟨fun p => (j p).1,j.data,fun _ => rfl⟩
  let r : Wire B (above T) := ⟨fun p => (p,(j p).2),Reads.input _,fun p => j.env p⟩
  exact (h k i hi).lift.pull r

theorem push {x : A → ℝ} (h : Coords A w) (hx : Expr A x) :
    Coords A (fun p => QE.push (x p) (w p)) := by
  intro B j i hi
  exact (Says.natEq hi (Reads.const 0)).branch (hx.pull j) (h j _ (hi.sub (Reads.const 1)))

theorem block (h : Coords A w) {a : A → Block} (ha : Seen A a) :
    Expr A (fun p => evalB (w p) (a p)) := by
  refine Expr.listSum (f := fun p (x : Word) => (x.map (w p)).prod) ha ?_
  intro B j x hx
  exact Expr.listProd (f := fun p => w (j p)) hx (fun k => h (j.next k))

theorem poly (h : Coords A w) {a : A → Poly} (ha : Seen A a) :
    Expr A (fun p => read (w p) (a p)) :=
  (h.block ha.fst).sub (h.block ha.snd)

theorem clause (h : Coords A w) {a : A → Clause} (ha : Seen A a) :
    Says A (fun p => pass (w p) (a p)) :=
  Says.onList (P := fun p (x : Atom) => RealQE.accepts x.1 (read (w p) x.2)) ha
    fun j _ hx => ((h.pull j).poly hx.snd).accept hx.fst

theorem holds (h : Coords A w) {a : A → Code} (ha : Seen A a) :
    Says A (fun p => QE.holds (w p) (a p)) :=
  Says.anyList (P := fun p (x : Piece) => pass (w p) (positive x)) ha fun j _ hx =>
    (h.pull j).clause (((Reads.const true).pair hx.snd.fst).cons hx.fst)

end Coords

#print axioms Coords.lift
#print axioms Coords.holds
end CubicMin.Machine.QE
