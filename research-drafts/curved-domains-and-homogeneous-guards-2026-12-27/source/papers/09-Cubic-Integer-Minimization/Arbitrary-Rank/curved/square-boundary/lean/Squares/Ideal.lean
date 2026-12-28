import Squares.DigitCost

/-!
Build exact rectangular tables at every base, including the zero base.
The same construction covers true witnesses and the distinguished origin.
-/
noncomputable section
namespace Squares.Digits.System
variable {d D : ℕ} (P : System d D) {R : Type} [CommRing R]

def slot (ξ M : R) (a : Start d D → R) : P.Col → R
  | .grid i j s => ξ^i.val * M^j.val * a s
  | .aux i j s => M * (ξ^(i.val+1) * M^j.val * a s)

def clean (ξ M : R) (a : Start d D → R) (r : Fin 4 → R) : P.Free R
  | .inl (c,k) => if k = 0 then P.slot ξ M a c else
      if k = 1 then (M^2+1)*ξ * P.slot ξ M a c else M * P.slot ξ M a c
  | .inr i => r i

def point (ξ M : R) (a : Start d D → R) (r : Fin 4 → R) : P.Pt R :=
  ⟨(M^2+1)*ξ, M, ((M^2+1)*ξ)^2 + M^2, P.clean ξ M a r⟩

variable (ξ M : R) (a : Start d D → R) (r : Fin 4 → R)

@[simp] theorem clean_val (c : P.Col) :
    P.clean ξ M a r (.inl (c,0)) = P.slot ξ M a c := by simp [clean]

@[simp] theorem clean_X (c : P.Col) :
    P.clean ξ M a r (.inl (c,1)) = (M^2+1)*ξ * P.slot ξ M a c := by simp [clean]

@[simp] theorem clean_M (c : P.Col) :
    P.clean ξ M a r (.inl (c,2)) = M * P.slot ξ M a c := by simp [clean]

theorem clean_grid (i : ℕ) (hi : i ≤ P.N) (j : ℕ) (hj : j ≤ P.N) (s : Start d D) :
    table (P.clean ξ M a r) i j s = ξ^i * M^j * a s := by
  simp [table, cell, slot, idx, min_eq_left hi, min_eq_left hj]

theorem clean_slot (i : ℕ) (hi : i ≤ P.N) (j : ℕ) (hj : j ≤ P.N) (s : Start d D) :
    P.slot ξ M a (P.cell i j s) = ξ^i * M^j * a s := by
  simp [cell, slot, idx, min_eq_left hi, min_eq_left hj]

@[simp] theorem clean_first (s : Start d D) : first (P.clean ξ M a r) s = a s := by
  simp [first, P.clean_grid ξ M a r 0 (Nat.zero_le _) 0 (Nat.zero_le _)]

theorem on_point [LinearOrder R] (bd : Bool) (one : a .one = 1) : On bd (P.point ξ M a r) := by
  refine ⟨?_,le_rfl,fun _ => rfl⟩
  exact (P.clean_first ξ M a r .one).trans one

theorem zero_guard (c : P.Col) : guard (P.point ξ M a r) c = 0 := by
  rw [guard_eq]
  simp [point]

theorem high_le (b : Bool) : P.high b ≤ P.J := by cases b <;> simp [high]

theorem zero_residual (n : R) (exactE : ∀ e, (P.expr e).exactVal ξ M a = 0)
    (input : ξ^P.J * (a (start D [P.input]) - n * a .one) = 0) (e : P.Err) :
    residual n (P.clean ξ M a r) e = 0 := by
  have hw := P.wide
  have grid := P.clean_grid ξ M a r
  have col := P.clean_slot ξ M a
  cases e with
  | next i j s =>
    rw [residual, clean_val, clean_M, col _ (by omega) _ (by omega), slot, sub_self]
  | cross i j s =>
    rw [residual, clean_M, grid _ (by omega) _ (by omega), clean_X, slot, slot,
      Fin.val_castSucc, pow_succ]
    ring
  | second b j s =>
    have := P.high_le b
    rw [residual, grid _ (by omega) _ (by omega), clean_M, col _ (by omega) _ (by omega),
      pow_succ M]
    ring
  | eqn b e =>
    have := P.high_le b
    have := P.fits e
    rw [residual, Read.read_exact grid _ _ _ (by omega), exactE, mul_zero]
  | input =>
    rw [residual, grid _ (by omega) _ (by omega), grid _ (by omega) _ (by omega),
      pow_zero, mul_one, mul_left_comm n, ← mul_sub]
    exact input

theorem zero_energy (n : R) (exactE : ∀ e, (P.expr e).exactVal ξ M a = 0)
    (input : ξ^P.J * (a (start D [P.input]) - n * a .one) = 0) :
    energy n (P.point ξ M a r) = 0 := by
  unfold energy
  rw [Finset.sum_eq_zero (fun c _ => P.zero_guard ξ M a r c), zero_add]
  apply Finset.sum_eq_zero
  intro e _
  exact (congrArg (fun x : R => x^2) (P.zero_residual ξ M a r n exactE input e)).trans
    (by simp)

def trueStart (D : ℕ) (ξ : R) (v : Fin d → R) : Start d D → R
  | .one => 1
  | .mon w => prod v w.val
  | .quo w => trueQ ξ v (topIndex w) w.val

theorem correct (v : Fin d → R) (w : Word d) (h : w.length ≤ D) :
    trueStart D ξ v (start D w) = prod v w := by
  by_cases hn : w = []
  · subst w; simp [prod, trueStart]
  · simp [start, hn, h, trueStart]

theorem true_digit (v : Fin d → R) (h : 1 ≤ D) :
    digit (trueStart D ξ v ∘ start D) = v := by
  funext i
  simpa [digit, prod] using correct ξ v [i] h

theorem true_expr (v : Fin d → R) (poly : ∀ l, ξ * P.lin (prod v) l = 0)
    (e : Equation d D P.e) : (P.expr e).exactVal ξ (code P.J ξ v) (trueStart D ξ v) = 0 := by
  cases e with
  | code => rw [P.evalCode _ _ _ rfl, true_digit ξ v P.pos, sub_self]
  | quo w =>
    rw [P.evalQuo]
    have previous : ∀ z : Word d, Below (topIndex w).val z → z.length ≤ D →
        (trueStart D ξ v ∘ start D) z = prod v z := fun z _ len => correct ξ v z len
    rw [eval_reading previous _ (top_below w) w.property.2,
      Function.comp_apply, correct _ _ _ w.property.2]
    simp [trueStart]
  | poly l =>
    rw [P.evalPoly]
    convert poly l using 2
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun x : R => (P.coeff l j : R)*x)
      (correct ξ v _ (P.degree j)))

def build (ξ : R) (v : Fin d → R) (r : Fin 4 → R) :=
  P.point ξ (code P.J ξ v) (trueStart D ξ v) r

theorem on_build [LinearOrder R] (bd : Bool) (v : Fin d → R) : On bd (P.build ξ v r) :=
  P.on_point _ _ _ _ bd rfl

theorem build_energy (v : Fin d → ℤ) (b n : ℤ) (padding : Fin 4 → ℤ)
    (valid : b = 0 ∨ P.Solves n v) : energy n (P.build b v padding) = 0 := by
  apply P.zero_energy
  · apply P.true_expr
    intro l
    rcases valid with h | h
    · rw [h, zero_mul]
    · rw [h.2 l, mul_zero]
  · rcases valid with h | h
    · rw [h, zero_pow (by have := P.jpos; omega), zero_mul]
    · rw [correct b v [P.input] P.pos]
      simp [prod, trueStart, h.1]

end Squares.Digits.System
