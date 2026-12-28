import Squares.Model
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Sets

/-! Independent coordinates. The one slot is deleted, with no linear
constraint remaining. The polynomial coefficients are over ℤ. -/

noncomputable section
namespace Squares

inductive Coord (d : ℕ) where
  | x
  | m
  | t
  | v (i : {i : Slot d // i ≠ .data .one})
  | p (i : Slot d)
  | u (i : Slot d)
  | q (i : Slot d)
  | w (i : Slot d)
  | pad (i : Fin 4)
  deriving DecidableEq, Fintype

abbrev MP (d : ℕ) := MvPolynomial (Coord d) ℤ

variable {d e : ℕ} {R : Type} [CommRing R]

def unpack (a : Coord d → R) : Point d R where
  x := a .x
  m := a .m
  t := a .t
  s := { v := fun i => if h : i ≠ .data .one then a (.v ⟨i,h⟩) else 1
         p := fun i => a (.p i)
         u := fun i => a (.u i)
         q := fun i => a (.q i)
         w := fun i => a (.w i) }
  pad i := a (.pad i)

def pack (z : Point d R) : Coord d → R
  | .x => z.x
  | .m => z.m
  | .t => z.t
  | .v i => z.s.v i.val
  | .p i => z.s.p i
  | .u i => z.s.u i
  | .q i => z.s.q i
  | .w i => z.s.w i
  | .pad i => z.pad i

theorem unpack_one (a : Coord d → R) : (unpack a).s.v (.data .one) = 1 := by simp [unpack]

theorem pack_unpack (a : Coord d → R) : pack (unpack a) = a := by
  funext i
  cases i with
  | v i => simp [pack, unpack, i.property]
  | _ => rfl

theorem unpack_pack (z : Point d R) (h1 : z.s.v (.data .one) = 1) : unpack (pack z) = z := by
  have hv : (unpack (pack z)).s.v = z.s.v := by
    funext i
    by_cases h : i = .data .one
    · subst i
      rw [unpack_one,h1]
    · simp [unpack,h,pack]
  change Point.mk z.x z.m z.t
    (Table.mk (unpack (pack z)).s.v z.s.p z.s.u z.s.q z.s.w) z.pad = z
  rw [hv]

def paraboloid [LE R] (bd : Bool) (a : Coord d → R) :=
  a .x ^ 2 + a .m ^ 2 ≤ a .t ∧ (bd = true → a .t = a .x ^ 2 + a .m ^ 2)

theorem unpack_on [LE R] (bd : Bool) (a : Coord d → R) :
    (unpack a).On bd ↔ paraboloid bd a :=
  ⟨fun h => h.2, fun h => ⟨unpack_one a,h⟩⟩

def Circuit.form (C : Circuit d e) (K n : ℤ) : MP d :=
  C.cubic K n (unpack MvPolynomial.X)

def Circuit.fixed (C : Circuit d e) (K : ℤ) : MP d :=
  let z : Point d (MP d) := unpack MvPolynomial.X
  (K : MP d)^2 * C.core z + padCost z.pad - z.x

def indexLift (a : Entry d) : Coord d := .v ⟨.lift a, by simp⟩

def parameter (C : Circuit d e) (K n : ℤ) (p : MP d) : MP d :=
  p + ((K : MP d)*MvPolynomial.X (indexLift (.digit C.input)) -
    (n : MP d)*((K : MP d)*MvPolynomial.X (indexLift .one)))^2

theorem form_eq (C : Circuit d e) (K n : ℤ) :
    C.form K n = parameter C K n (C.fixed K) := by
  rw [Circuit.form, Circuit.one_square]
  rfl

section Morphisms
variable {S : Type} [CommRing S]

def Table.map (s : Table d R) (f : R →+* S) : Table d S :=
  ⟨f ∘ s.v, f ∘ s.p, f ∘ s.u, f ∘ s.q, f ∘ s.w⟩

def Point.map (z : Point d R) (f : R →+* S) : Point d S :=
  ⟨f z.x, f z.m, f z.t, z.s.map f, f ∘ z.pad⟩

theorem map_report (C : Circuit d e) (f : R →+* S) (s : Table d R) (i : Report d e) :
    f (C.report s i) = C.report (s.map f) i := by
  cases i with
  | small a => cases a <;> simp [Circuit.report, small, Table.map]
  | _ => simp [Circuit.report, step, Circuit.lin, Table.map, map_sum]

theorem map_col (z : Point d R) (f : R →+* S) (i : Slot d) :
    f (z.col i) = (z.map f).col i := by
  simp [Point.col, Point.map, Table.map, guard, map_ofNat]

theorem map_cubic (C : Circuit d e) (f : R →+* S) (K n : R) (z : Point d R) :
    f (C.cubic K n z) = C.cubic (f K) (f n) (z.map f) := by
  simp only [Circuit.cubic, Circuit.energy, Circuit.core, map_add, map_mul,
    map_sub, map_sum, map_pow, map_report, map_col, padCost, Circuit.moving]
  rfl

theorem map_unpack (f : R →+* S) (a : Coord d → R) :
    (unpack a).map f = unpack (f ∘ a) := by
  have hv : ((unpack a).map f).s.v = (unpack (f ∘ a)).s.v := by
    funext i
    by_cases h : i = .data .one
    · subst i
      simp [Point.map, Table.map, unpack_one]
    · simp [Point.map, Table.map, unpack, h]
  change Point.mk (f (a .x)) (f (a .m)) (f (a .t))
    (Table.mk ((unpack a).map f).s.v _ _ _ _) _ = _
  rw [hv]
  rfl
end Morphisms

theorem form_eval (C : Circuit d e) (K n : ℤ) (a : Coord d → ℤ) :
    MvPolynomial.eval a (C.form K n) = C.cubic K n (unpack a) := by
  rw [Circuit.form, map_cubic, map_unpack]
  have ha : MvPolynomial.eval a ∘ MvPolynomial.X = a := by funext i; simp
  rw [ha]
  simp

theorem form_eval₂ (C : Circuit d e) (K n : ℤ) (a : Coord d → R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) a (C.form K n) =
      C.cubic (K : R) (n : R) (unpack a) := by
  rw [Circuit.form, map_cubic, map_unpack]
  have ha : MvPolynomial.eval₂Hom (Int.castRingHom R) a ∘ MvPolynomial.X = a := by
    funext i
    simp
  rw [ha]
  simp

end Squares
