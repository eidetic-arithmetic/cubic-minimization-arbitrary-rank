import Squares.Readings

/-! Compile the code, all quotient equations and ξP into bounded linear reports. -/
noncomputable section
namespace Squares.Digits

variable {d D : ℕ}

def expansionRead (D J : ℕ) (i : Fin d) : ℕ → Word d → Read (Start d D)
  | 0, w => .start (start D w)
  | k+1, w =>
    let p := expansionRead D J i k w
    .sub (.sub (.shift 0 1 p) (.shift (2*J) 0 p))
      (.sum fun j => if j < i then
        .shift (2*j.val) 0 (expansionRead D J i k (j::w)) else .zero)

theorem evalExpansion {R : Type} [CommRing R] (ξ M : R) (a : Start d D → R)
    (J : ℕ) (i : Fin d) (k : ℕ) (w : Word d) :
    (expansionRead D J i k w).exactVal ξ M a =
    expandPower J M ξ (fun v => a (start D v)) i k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    simp only [expansionRead, Read.exactVal, Read.exact_sum, expandPower,
      ih, pow_zero, pow_one, one_mul, mul_one, sub_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [Read.exactVal, ih]

inductive Equation (d D e : ℕ)
  | code
  | quo (w : Mono d D)
  | poly (l : Fin e)
  deriving DecidableEq, Fintype

namespace System
variable (P : System d D)

def expr : Equation d D P.e → Read (Start d D)
  | .code =>
    .sub (.sub (.shift 0 1 (.start .one)) (.shift (2*P.J) 0 (.start .one)))
      (.sum fun j : Fin d => .shift (2*j.val) 0 (.start (start D [j])))
  | .quo w =>
    let i := topIndex w
    let k := w.val.count i
    .sub (.shift (2*i.val*k) 0 (.add (.start (.mon w)) (.shift 2 0 (.start (.quo w)))))
      (expansionRead D P.J i k (eraseAll i w.val))
  | .poly l =>
    .shift 1 0 (.sum fun j => .scale (P.coeff l j) (.start (start D (P.term j))))

/-- A square grid is a permissible rectangular grid. -/
def N := max (3*P.J+1) (P.J + Finset.univ.sup (fun e => (P.expr e).depth))

theorem wide : 3*P.J+1 ≤ P.N := le_max_left _ _

theorem fits (e : Equation d D P.e) : P.J + (P.expr e).depth ≤ P.N :=
  (Nat.add_le_add_left (Finset.le_sup (f := fun t => (P.expr t).depth)
    (Finset.mem_univ e)) _).trans (le_max_right _ _)

variable {R : Type} [CommRing R] (ξ M : R) (a : Start d D → R)

theorem evalCode (one : a .one = 1) :
    (P.expr .code).exactVal ξ M a = M - code P.J ξ (digit (a ∘ start D)) := by
  simp [expr, Read.exactVal, code, digit, one, sub_add_eq_sub_sub]

theorem evalQuo (w : Mono d D) :
    (P.expr (.quo w)).exactVal ξ M a =
      reading P.J M ξ (a ∘ start D) (a (.quo w)) (topIndex w) w.val := by
  simp [expr, Read.exactVal, reading, evalExpansion, Function.comp_def]

theorem evalPoly (l : Fin P.e) :
    (P.expr (.poly l)).exactVal ξ M a = ξ * P.lin (a ∘ start D) l := by
  simp [expr, Read.exactVal, lin]

theorem accepted {ξ M n : ℤ} (b : Start d D → ℤ)
    (hx : ξ ≠ 0) (one : b .one = 1)
    (hs : ∀ w : Mono d D, 4 * |b (.mon w)| < |ξ|)
    (input : b (start D [P.input]) = n)
    (good : ∀ e, (P.expr e).exactVal ξ M b = 0) :
    P.Solves n (digit (b ∘ start D)) ∧ M = code P.J ξ (digit (b ∘ start D)) := by
  have hc := good .code
  rw [P.evalCode _ _ _ one] at hc
  have cod := sub_eq_zero.mp hc
  have rep : Reports D P.J M ξ (b ∘ start D) := by
    intro i w hi lo len
    have ne : w ≠ [] := by rintro rfl; simp at hi
    let v : Mono d D := ⟨w,ne,len⟩
    have eq : topIndex v = i := by
      have := lo (topIndex v) (mem_top v)
      exact le_antisymm (Nat.le_of_lt_succ this) (le_top v hi)
    have h := good (.quo v)
    rw [evalQuo, eq] at h
    exact ⟨b (.quo v), h⟩
  have exactSlots := all_products hx (by simpa [Function.comp_def] using one)
    cod (fun w ne len => by simpa [start, ne, len] using hs ⟨w,ne,len⟩) rep
  refine ⟨⟨input, fun l => ?_⟩, cod⟩
  have h := good (.poly l)
  rw [evalPoly] at h
  have h' := (mul_eq_zero.mp h).resolve_left hx
  rw [← h']
  apply Finset.sum_congr rfl
  intro i _
  rw [exactSlots _ (P.degree i)]

end System
end Squares.Digits
