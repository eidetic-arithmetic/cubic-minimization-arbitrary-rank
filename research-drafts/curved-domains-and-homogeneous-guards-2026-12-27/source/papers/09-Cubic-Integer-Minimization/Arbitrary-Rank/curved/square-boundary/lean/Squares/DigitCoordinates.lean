import Squares.DigitCost
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Sets

/-! Actual independent coordinates of the earlier cubic. The fixed slot is
deleted. The only moving term is a square on two other free coordinates. -/
noncomputable section
namespace Squares.Digits

variable {d D : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem Read.map_read {A : Type} (f : R →+* S) (w : ℕ → ℕ → A → R)
    (p : Read A) (i j : ℕ) :
    f (p.read w i j) = p.read (fun x y a => f (w x y a)) i j := by
  induction p generalizing i j with
  | zero => simp [read]
  | start s => rfl
  | add p q hp hq => simp [read, hp, hq]
  | sub p q hp hq => simp [read, hp, hq]
  | scale c p hp => simp [read, hp]
  | shift u v p hp => exact hp _ _

namespace System

inductive Coord (P : System d D)
  | x
  | m
  | t
  | free (i : {i : P.Var // i ≠ P.unit})
  deriving Fintype, DecidableEq

abbrev MP (P : System d D) := MvPolynomial P.Coord ℤ

variable {P : System d D}

def unpack (a : P.Coord → R) : P.Pt R :=
  ⟨a .x, a .m, a .t, fun i => if h : i ≠ P.unit then a (.free ⟨i,h⟩) else 1⟩

def pack (z : P.Pt R) : P.Coord → R
  | .x => z.X
  | .m => z.M
  | .t => z.t
  | .free i => z.f i.val

theorem unpack_one (a : P.Coord → R) : (unpack a).f P.unit = 1 := by simp [unpack]

theorem pack_unpack (a : P.Coord → R) : pack (unpack a) = a := by
  funext i
  cases i with
  | free i => simp [pack, unpack, i.property]
  | _ => rfl

theorem unpack_pack (z : P.Pt R) (h : z.f P.unit = 1) : unpack (pack z) = z := by
  have hf : (unpack (pack z)).f = z.f := by
    funext i
    by_cases hi : i = P.unit
    · subst i; rw [unpack_one, h]
    · simp [pack, unpack, hi]
  change Pt.mk z.X z.M z.t (unpack (pack z)).f = z
  rw [hf]

def paraboloid [LinearOrder R] (bd : Bool) (a : P.Coord → R) :=
  a .x ^ 2 + a .m ^ 2 ≤ a .t ∧ (bd = true → a .t = a .x ^ 2 + a .m ^ 2)

theorem unpack_on [LinearOrder R] (bd : Bool) (a : P.Coord → R) :
    On bd (unpack a) ↔ paraboloid bd a :=
  ⟨fun h => h.2, fun h => ⟨unpack_one a,h⟩⟩

def Pt.map (z : P.Pt R) (f : R →+* S) : P.Pt S :=
  ⟨f z.X,f z.M,f z.t,f ∘ z.f⟩

theorem map_residual (f : R →+* S) (n : R) (a : P.Free R) (e : P.Err) :
    f (residual n a e) = residual (f n) (P := P) (f ∘ a) e := by
  cases e with
  | eqn b l => exact Read.map_read f (table a) (P.expr l) _ _
  | _ => simp [residual, table]

theorem map_guard (f : R →+* S) (z : P.Pt R) (c : P.Col) :
    f (guard z c) = guard (z.map f) c := by simp [Pt.map, guard, map_ofNat]

theorem map_penalty (f : R →+* S) (z : P.Pt R) :
    f (penalty z.M z.f) = penalty (z.map f).M (z.map f).f := by
  rw [penalty, penalty, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> simp [Pt.map, cost, first, base, table, map_ofNat]

theorem map_cubic (f : R →+* S) (n : R) (z : P.Pt R) :
    f (cubic n z) = cubic (f n) (z.map f) := by
  simp only [cubic, energy, map_penalty, map_sum, map_add, map_mul, map_ofNat,
    map_sub, map_pow, map_guard, map_residual, padCost]
  rfl

theorem map_unpack (f : R →+* S) (a : P.Coord → R) :
    (unpack a).map f = unpack (f ∘ a) := by
  have hf : ((unpack a).map f).f = (unpack (f ∘ a)).f := by
    funext i
    simp only [Pt.map, unpack, Function.comp_apply]
    split <;> simp
  exact congrArg (Pt.mk (f (a .x)) (f (a .m)) (f (a .t))) hf

open MvPolynomial

def form (P : System d D) (n : ℤ) : P.MP := cubic (n : P.MP) (unpack X)

theorem form_eval (P : System d D) (n : ℤ) (a : P.Coord → ℤ) :
    eval a (P.form n) = cubic n (unpack a) := by
  rw [form, map_cubic, map_unpack]
  have ha : eval a ∘ X = a := by funext i; simp
  rw [ha]
  simp

theorem form_eval₂ (P : System d D) (n : ℤ) (a : P.Coord → R) :
    eval₂Hom (Int.castRingHom R) a (P.form n) = cubic (n : R) (unpack a) := by
  rw [form, map_cubic, map_unpack]
  have ha : eval₂Hom (Int.castRingHom R) a ∘ X = a := by funext i; simp
  rw [ha]
  simp

variable (P)

theorem shifted_ne (s : Start d D) : (Sum.inl (P.cell P.J 0 s,0) : P.Var) ≠ P.unit := by
  have hw := P.wide
  have hp := P.jpos
  simp [unit, cell, idx, min_eq_left (show P.J ≤ P.N by omega)]
  omega

def shifted (s : Start d D) : P.Coord :=
  .free ⟨.inl (P.cell P.J 0 s,0), P.shifted_ne s⟩

theorem shift_read (a : P.Coord → R) (s : Start d D) :
    table (unpack a).f P.J 0 s = a (P.shifted s) := by
  simp [unpack, table, P.shifted_ne s, shifted]

def inputVar : P.Coord := P.shifted (start D [P.input])

def fixed : P.MP := P.form 0 - (128 * X P.inputVar)^2

def family (Q : P.MP) (n : ℕ) : P.MP :=
  Q + (128*X P.inputVar - (n : P.MP) * (128*X (P.shifted .one)))^2

theorem moving_eq (n : R) (a : P.Coord → R) :
    cubic n (unpack a) - cubic 0 (unpack a) =
      (128*a P.inputVar - n*(128*a (P.shifted .one)))^2 - (128*a P.inputVar)^2 := by
  have he : energy n (unpack a) - energy 0 (unpack a) =
      (a P.inputVar - n*a (P.shifted .one))^2 - (a P.inputVar)^2 := by
    rw [energy, energy, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single (Residual.input : P.Err)]
    · simp [residual, P.shift_read, inputVar]
    · intro r _ hr
      cases r <;> simp_all only [residual, sub_self, ne_eq, not_true_eq_false]
    · simp
  unfold cubic
  linear_combination 128^2 * he

theorem form_eq (n : ℕ) : P.family P.fixed n = P.form n := by
  have h := P.moving_eq (n : P.MP) X
  unfold family fixed form
  rw [Int.cast_natCast, Int.cast_zero]
  rw [sub_eq_iff_eq_add.mp h]
  abel

end System
end Squares.Digits
