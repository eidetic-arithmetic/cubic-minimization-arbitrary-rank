import Squares.Methods

/-!
Returning data with their proofs. The domain can be empty for the threshold
test. For an optimization run on a known nonempty domain, no point of it
needs to be supplied to the search.
-/

namespace Squares.One.Search
open Polynomial Filter Set Curve Squares.One.Lattice

variable {J : Type} (D : Set (J → ℤ)) (F : Cost J)

inductive Answer : Type where
  | minimum (m : ℤ) (z : J → ℤ) (ok : z ∈ D) (hit : F z = m) (best : ∀ w ∈ D, m ≤ F w)
  | unbounded (v : J → Curve) (path : Escape D F v)

namespace Method
variable {D F} [Fintype J] [DecidableEq J] (A : Method D F)

def allowed (z : J → ℤ) : Seek (z ∈ D) :=
  let _ := A.point z
  Seek.check (z ∈ D)

def low (m : ℤ) : Seek (∃ z ∈ D, F z ≤ m) :=
  ((Supply.coded ℤ).vec J).some fun z => (A.allowed z).both (Seek.check (F z ≤ m))

def threshold (m : ℤ) : Decidable (∃ z ∈ D, F z ≤ m) :=
  (A.low m).decideBy ((A.floor (m+1)).iff (by
    simp only [not_exists,not_and,not_le,Int.add_one_le_iff]))

def atPoint (z : J → ℤ) : Seek (z ∈ D ∧ ∀ w ∈ D, F z ≤ F w) :=
  (A.allowed z).both (A.floor (F z))

variable [Encodable J]

def result (hne : D.Nonempty) : Answer D F :=
  let ints := Supply.coded ℤ
  let _ : ∀ n, Encodable ((ints.vec J).Idx n) :=
    fun n => (inferInstance : Encodable (J → Fin (n+1)))
  let _ : ∀ n, Encodable ((curves.vec J).Idx n) :=
    fun n => (inferInstance : Encodable (J → Fin (n+1)))
  let _ := A.below
  if h : Unbounded D F.run then
    let v := (curves.vec J).pick A.falling (escape_iff.mpr (A.structural.unbounded_iff.mp h))
    .unbounded v.val v.property
  else
    let z := (ints.vec J).pick A.atPoint
      ((A.structural.lower (fun e => h e.unbounded)).minimum hne)
    .minimum _ z.val z.property.1 rfl z.property.2

def minimum (hne : D.Nonempty) : Option (ℤ × (J → ℤ)) :=
  match A.result hne with
  | .minimum m z _ _ _ => some (m,z)
  | .unbounded .. => none

theorem minimum_spec (hne : D.Nonempty) :
    match A.minimum hne with
    | none => ∀ m, ∃ z ∈ D, F z < m
    | some (m,z) => z ∈ D ∧ F z = m ∧ ∀ w ∈ D, m ≤ F w := by
  unfold minimum
  cases A.result hne with
  | unbounded v h => exact (escape_iff.mp ⟨v,h⟩).unbounded
  | minimum _ _ a b c => exact ⟨a,b,c⟩

end Method

instance {I : Type} [Encodable I] : Encodable (Cubic.Var I) :=
  Encodable.ofEquiv (Option (Option I))
    { toFun := fun
        | .x => none
        | .t => some none
        | .free i => some (some i)
      invFun := fun
        | none => .x
        | some none => .t
        | some (some i) => .free i
      left_inv := by rintro (_|_|_) <;> rfl
      right_inv := by rintro (_|(_|_)) <;> rfl }

end Squares.One.Search
