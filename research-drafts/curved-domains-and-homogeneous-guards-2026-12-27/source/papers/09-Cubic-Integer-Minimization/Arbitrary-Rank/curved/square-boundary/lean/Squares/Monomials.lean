import Squares.Ratio

/-!
A word in Fin d indexes a monomial. The function u can assign all permutations
the same slot, as in the paper. The decoder does not even need this symmetry.
The recursion 'expandPower' implements the bracket in the quotient report
without using any product rule for the untrusted slots.
-/
namespace Squares.Digits

variable {d D J : ℕ}
abbrev Word (d : ℕ) := List (Fin d)

def Below (n : ℕ) (w : Word d) : Prop := ∀ j ∈ w, j.val < n

def eraseAll (i : Fin d) (w : Word d) : Word d := w.filter (· != i)

theorem length_erase (i : Fin d) (w : Word d) :
    (eraseAll i w).length + w.count i = w.length := by
  induction w with
  | nil => simp [eraseAll]
  | cons j rest ih =>
    by_cases h : j = i
    · subst j; simp [eraseAll] at ih ⊢; omega
    · simp [eraseAll, h] at ih ⊢; omega

section Ring
variable {R : Type} [CommRing R]

def prod (a : Fin d → R) (w : Word d) := (w.map a).prod

theorem prod_erase (a : Fin d → R) (i : Fin d) (w : Word d) :
    prod a w = prod a (eraseAll i w) * (a i)^(w.count i) := by
  induction w with
  | nil => simp [eraseAll, prod]
  | cons j rest ih =>
    change a j * prod a rest = _
    rw [ih]
    by_cases h : j = i
    · subst j
      simp [eraseAll, pow_succ]
      ring
    · simp [eraseAll, h, prod, mul_assoc]

def code (J : ℕ) (ξ : R) (a : Fin d → R) :=
  ξ^(2*J) + ∑ j, ξ^(2*j.val) * a j

def earlier (ξ : R) (a : Fin d → R) (i : Fin d) :=
  ∑ j, if j < i then ξ^(2*j.val) * a j else 0

def later (ξ : R) (a : Fin d → R) (i : Fin d) :=
  ∑ j, if i < j then ξ^(2*(j.val-i.val-1)) * a j else 0

theorem split_code (ξ : R) (a : Fin d → R) (i : Fin d) :
    code J ξ a - ξ^(2*J) - earlier ξ a i =
      ξ^(2*i.val) * (a i + ξ^2 * later ξ a i) := by
  have ind : (∑ j : Fin d, if j = i then a j else 0) = a i := by simp
  unfold code earlier later
  rw [add_sub_cancel_left, ← Finset.sum_sub_distrib, ← ind,
      Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with h | h | h
  · simp [h, h.ne, h.not_gt]
  · subst j; simp
  · simp only [ite_eq_right h.not_gt, ite_eq_right h.ne', ite_eq_left h, sub_zero, zero_add,
      ← mul_assoc, ← pow_add]
    rw [show 2*i.val + (2 + 2*(j.val-i.val-1)) = 2*j.val by omega]

def expandPower (J : ℕ) (M ξ : R) (u : Word d → R) (i : Fin d) :
    ℕ → Word d → R
  | 0, w => u w
  | k+1, w => (M - ξ^(2*J)) * expandPower J M ξ u i k w -
      ∑ j, if j < i then ξ^(2*j.val) * expandPower J M ξ u i k (j::w) else 0

theorem expansion {M ξ : R} {a : Fin d → R} {u : Word d → R} {i : Fin d}
    (previous : ∀ v : Word d, Below i.val v → v.length ≤ D → u v = prod a v)
    (k : ℕ) (w : Word d) (lo : Below i.val w) (len : w.length + k ≤ D) :
    expandPower J M ξ u i k w = prod a w * (M - ξ^(2*J) - earlier ξ a i)^k := by
  induction k generalizing w with
  | zero => simp [expandPower, previous w lo len]
  | succ k ih =>
    rw [expandPower, ih w lo (by omega)]
    have hs :
        (∑ j, if j < i then ξ^(2*j.val) * expandPower J M ξ u i k (j::w) else 0)
        = earlier ξ a i * (prod a w * (M - ξ^(2*J) - earlier ξ a i)^k) := by
      conv_rhs => lhs; unfold earlier
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split
      next hj =>
        have hjw : Below i.val (j::w) := by
          intro l hl
          rcases List.mem_cons.mp hl with he | he
          · exact he ▸ hj
          · exact lo l he
        rw [ih (j::w) hjw (by simp; omega), show prod a (j::w) = a j * prod a w by rfl]
        ring
      next => simp
    rw [hs, pow_succ]
    ring

/-- A polynomial quotient, with no division at ξ=0. -/
def quotient (c b a : R) : ℕ → R
  | 0 => 0
  | k+1 => (a+c*b) * quotient c b a k + b*a^k

theorem quotient_eq (c b a : R) (k : ℕ) :
    (a+c*b)^k = a^k + c * quotient c b a k := by
  induction k with
  | zero => simp [quotient]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, quotient]
    ring

def trueQ (ξ : R) (a : Fin d → R) (i : Fin d) (w : Word d) :=
  prod a (eraseAll i w) * quotient (ξ^2) (later ξ a i) (a i) (w.count i)

def reading (J : ℕ) (M ξ : R) (u : Word d → R) (q : R) (i : Fin d) (w : Word d) :=
  ξ^(2*i.val*w.count i) * (u w + ξ^2*q) -
    expandPower J M ξ u i (w.count i) (eraseAll i w)

theorem eval_reading {ξ : R} {a : Fin d → R} {u : Word d → R} {i : Fin d}
    (previous : ∀ v : Word d, Below i.val v → v.length ≤ D → u v = prod a v)
    (w : Word d) (lo : Below (i.val+1) w) (len : w.length ≤ D) (q : R) :
    reading J (code J ξ a) ξ u q i w =
    ξ^(2*i.val*w.count i) * (u w + ξ^2*q - (prod a w + ξ^2*trueQ ξ a i w)) := by
  have he : Below i.val (eraseAll i w) := by
    intro j hj
    obtain ⟨hm, hn⟩ := List.mem_filter.mp hj
    have hne : j ≠ i := by simpa using hn
    have := lo j hm
    omega
  unfold reading
  rw [expansion previous _ _ he (by rw [length_erase]; exact len), split_code,
    mul_pow, quotient_eq, pow_mul ξ (2*i.val), prod_erase a i w]
  unfold trueQ
  ring

end Ring
end Squares.Digits
