import Squares.Coordinates
import Squares.Embedding

/-!
Coordinates for a fixed domain with extra free variables. Use the x slot
for the price parameter. The multiplier and height slots disappear.
-/
noncomputable section
namespace Squares.One
open Squares
abbrev Extra (d : ℕ) := {i : Coord d // i ≠ .m ∧ i ≠ .t}
abbrev Joint (I : Type) (d : ℕ) := I ⊕ Extra d
namespace Joint
variable {I R : Type} {d : ℕ}

def base (z : Joint I d → R) (i : I) := z (.inl i)
def price (z : Joint I d → R) := z (.inr ⟨.x,by simp⟩)
def liftIndex (a : Entry d) : Joint I d := .inr ⟨indexLift a, by simp [indexLift]⟩

variable [CommRing R]

def wire (z : Joint I d → R) (i : Coord d) :=
  if h : i ≠ .m ∧ i ≠ .t then z (.inr ⟨i,h⟩) else 0

def view (z : Joint I d → R) (x m t : R) := { unpack (wire z) with x, m, t }

def write (b : I → R) (u : R) (p : Point d R) : Joint I d → R :=
  Sum.elim b (fun i => if i.val = .x then u else pack p i.val)

omit [CommRing R] in
theorem base_write (b : I → R) (u : R) (p : Point d R) : base (write b u p) = b := rfl

omit [CommRing R] in
theorem price_write (b : I → R) (u : R) (p : Point d R) : price (write b u p) = u := rfl

theorem one (z : Joint I d → R) (x m t : R) :
    (view z x m t).s.v (.data .one) = 1 := unpack_one _

theorem write_view (z : Joint I d → R) (x m t : R) :
    write (base z) (price z) (view z x m t) = z := by
  funext j
  rcases j with i|⟨i,hm,ht⟩
  · rfl
  cases i with
  | m => exact (hm rfl).elim
  | t => exact (ht rfl).elim
  | x => rfl
  | v j => simp [write,pack,view,unpack,wire,j.property]
  | _ => rfl

theorem view_write (b : I → R) (u : R) (p : Point d R) (h : p.s.v (.data .one) = 1) :
    view (write b u p) p.x p.m p.t = p := by
  let z := view (write b u p) p.x p.m p.t
  have eq : pack z = pack p := by
    funext i
    cases i with
    | v j => simp [z,write,pack,view,unpack,wire,j.property]
    | _ => rfl
  exact (unpack_pack z (one _ _ _ _)).symm.trans ((congrArg unpack eq).trans (unpack_pack p h))

end Joint
end Squares.One
