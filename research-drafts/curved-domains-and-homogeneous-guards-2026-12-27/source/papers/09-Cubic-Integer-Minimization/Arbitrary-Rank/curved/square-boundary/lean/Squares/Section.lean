import Squares.Model
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Exact Horner rows over any commutative ring, including ℤ and ℤ[Y].
These identities make no sign or nonvanishing assumption on X or M. -/

namespace Squares

variable {d e : ℕ} {R : Type} [CommRing R]

def code (x : R) (a : Fin d → R) (j : ℕ) : R :=
  if h : j < d then x * code x a (j+1) + a ⟨j,h⟩ else 1
termination_by d-j

theorem code_fin (x : R) (a : Fin d → R) (j : Fin d) :
    code x a j.val = x * code x a (j.val+1) + a j := by
  rw [code, dite_eq_left j.isLt]

theorem code_last (x : R) (a : Fin d → R) (j : ℕ) (hj : d ≤ j) :
    code x a j = 1 := by rw [code, dite_eq_right (not_lt.mpr hj)]

def fill (x : R) (a : Fin d → R) : Slot d → R
  | .data i => entries a i
  | .horner i j => entries a (top i) * code x a j.val
  | .lift i => x * entries a i

theorem fill_pos (x : R) (a : Fin d → R) (i : Row d) (j : ℕ) :
    fill x a (pos i j) = entries a (top i) * code x a j := by
  unfold pos
  split
  · rfl
  · rename_i hj
    rw [code_last x a j (not_lt.mp hj), mul_one]
    rfl

theorem fill_step (x : R) (a : Fin d → R) (i : Row d) (j : Fin d) :
    fill x a (.horner i j) - fill x a (.data (cell i j)) - x * fill x a (pos i (j.val+1)) = 0 := by
  rw [fill_pos]
  have hc : entries a (cell i j) = entries a (top i) * a j := by
    cases i <;> simp [entries, top, cell]
  change entries a (top i) * code x a j.val - entries a (cell i j) - _ = 0
  rw [code_fin, hc]
  ring

def products (x m : R) (v : Slot d → R) : Table d R where
  v := v
  p i := m * v i
  u i := x * v i
  q i := x * (m * v i)
  w i := m * (m * v i)

def exactPoint (x : R) (a : Fin d → R) : Point d R where
  x := x
  m := code x a 0
  t := x^2 + (code x a 0)^2
  s := products x (code x a 0) (fill x a)
  pad _ := 0

theorem exactPoint_on [Preorder R] (bd : Bool) (x : R) (a : Fin d → R) :
    (exactPoint x a).On bd := ⟨rfl, le_rfl, fun _ => rfl⟩

theorem exactPoint_col (x : R) (a : Fin d → R) (i : Slot d) :
    (exactPoint x a).col i = 0 := by
  simp only [Point.col, exactPoint, products, guard_eq]
  ring

def chargeData (a : Fin d → R) : Report d e → R
  | .small i => small (entries a) i
  | _ => 0

def cost (e : ℕ) (K : R) (a : Fin d → R) :=
  K^2 * ∑ j : Report d e, chargeData a j ^ 2

theorem exactPoint_report (C : Circuit d e) (x : R) (a : Fin d → R)
    (hg : ∀ j, C.lin (entries a) j = 0) (r : Report d e) :
    C.report (exactPoint x a).s r = chargeData a r := by
  cases r with
  | small i => rfl
  | step i j => exact fill_step x a i j
  | stepP i j =>
    simp only [Circuit.report, exactPoint, products, step, chargeData]
    linear_combination (code x a 0) * fill_step x a i j
  | lifted i => simp [Circuit.report, exactPoint, products, fill, chargeData]
  | liftedP i =>
    simp only [Circuit.report, exactPoint, products, fill, chargeData]
    ring
  | last i =>
    simp only [Circuit.report, exactPoint, products, chargeData, fill_pos]
    rw [fill, mul_comm, sub_self]
  | lastP i =>
    simp only [Circuit.report, exactPoint, products, chargeData, fill_pos]
    rw [fill]
    ring
  | gate j =>
    change C.lin (fun i => x * entries a i) j = 0
    have h : C.lin (fun i => x * entries a i) j = x * C.lin (entries a) j := by
      unfold Circuit.lin
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h, hg, mul_zero]

theorem exact_value (C : Circuit d e) (K n x : R) (a : Fin d → R)
    (hin : a C.input = n) (hg : ∀ j, C.lin (entries a) j = 0) :
    C.cubic K n (exactPoint x a) = cost e K a - x := by
  have hm : C.moving n (exactPoint x a).s = 0 := by
    simp only [Circuit.moving, exactPoint, products, fill, entries, hin]
    ring
  simp only [Circuit.cubic, Circuit.energy, Circuit.core, exactPoint_col, hm,
    exactPoint_report C x a hg, Finset.sum_const_zero, zero_add, zero_pow (by decide : 2 ≠ 0),
    add_zero, cost]
  simp [exactPoint, padCost]

def sectionPoint (e : ℕ) (K : R) (a : Fin d → R) (y : R) :=
  exactPoint (cost e K a - y) a

theorem right_inverse (C : Circuit d e) (K n y : R) (a : Fin d → R)
    (hin : a C.input = n) (hg : ∀ j, C.lin (entries a) j = 0) :
    C.cubic K n (sectionPoint e K a y) = y := by
  unfold sectionPoint
  rw [exact_value C K n _ a hin hg, sub_sub_cancel]

theorem Circuit.member_section {C : Circuit d e} {n : ℤ} (ha : C.Accepts n) (K : ℤ) :
    ∃ z : Point d (Polynomial ℤ),
      z.s.v (.data .one) = 1 ∧ z.t = z.x^2 + z.m^2 ∧
      C.cubic (K : Polynomial ℤ) (n : Polynomial ℤ) z = Polynomial.X := by
  obtain ⟨a,hin,hg⟩ := ha
  let a' := fun i => (a i : Polynomial ℤ)
  have hg' (j) : C.lin (entries a') j = 0 := by
    have hm (i : Entry d) : entries a' i = ((entries a i : ℤ) : Polynomial ℤ) := by
      cases i <;> simp [entries, a']
    have hj := congrArg (Int.castRingHom (Polynomial ℤ)) (hg j)
    simpa [Circuit.lin, map_sum, hm] using hj
  exact ⟨sectionPoint e (K : Polynomial ℤ) a' Polynomial.X, rfl, rfl,
    right_inverse C _ _ _ _ (congrArg (fun t : ℤ => (t : Polynomial ℤ)) hin) hg'⟩

end Squares
