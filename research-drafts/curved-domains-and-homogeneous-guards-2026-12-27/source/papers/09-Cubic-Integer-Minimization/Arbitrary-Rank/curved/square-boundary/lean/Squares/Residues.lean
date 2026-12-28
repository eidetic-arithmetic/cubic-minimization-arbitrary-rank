import Squares.Monomials

/-! No-carry proof with both inductions, for arbitrary d and D. -/
namespace Squares.Digits
variable {ξ M : ℤ} {d D J : ℕ}

theorem carry {a b c q r : ℤ}
    (ha : 4 * |a| < |ξ|) (hb : 4 * |b| < |ξ|) (hc : 4 * |c| < |ξ|)
    (eq : c + ξ^2*q = a*b + ξ^2*r) : c = a*b := by
  have hab : 16 * |a*b| < ξ^2 := by
    rw [abs_mul]
    nlinarith only [sq_abs ξ, mul_lt_mul_of_pos_right ha (show 0 < |ξ| by
      have := abs_nonneg a; omega), mul_le_mul_of_nonneg_left hb.le
        (show 0 ≤ 4*|a| by positivity)]
  have hd : |c-a*b| < ξ^2 := by
    linarith only [abs_sub c (a*b), hc, abs_le_square ξ, hab, abs_nonneg (a*b)]
  have same : r-q = 0 := by
    apply multiple_zero (a := ξ^2)
    rw [show ξ^2*(r-q) = c-a*b by linarith only [eq]]
    exact hd
  rw [sub_eq_zero.mp same] at eq
  exact add_right_cancel eq

def digit {R : Type} (u : Word d → R) (i : Fin d) := u [i]

def Reports (D J : ℕ) (M ξ : ℤ) (u : Word d → ℤ) : Prop :=
  ∀ (i : Fin d) (w : Word d), i ∈ w → Below (i.val+1) w → w.length ≤ D →
    ∃ q : ℤ, reading J M ξ u q i w = 0

theorem all_products {u : Word d → ℤ}
    (hx : ξ ≠ 0) (one : u [] = 1) (cod : M = code J ξ (digit u))
    (small : ∀ w, w ≠ [] → w.length ≤ D → 4 * |u w| < |ξ|)
    (rep : Reports D J M ξ u) :
    ∀ w, w.length ≤ D → u w = prod (digit u) w := by
  subst M
  suffices claim : ∀ n ≤ d, ∀ w : Word d, Below n w → w.length ≤ D →
      u w = prod (digit u) w by
    exact fun w len => claim d le_rfl w (fun i _ => i.isLt) len
  intro n bound
  induction n with
  | zero =>
    intro w lo _
    cases w with
    | nil => simpa [prod] using one
    | cons j w => exact False.elim (Nat.not_lt_zero _ (lo j (by simp)))
  | succ n ih =>
    let i : Fin d := ⟨n, bound⟩
    have prev : ∀ w : Word d, Below i.val w → w.length ≤ D → u w = prod (digit u) w :=
      ih (by omega)
    intro w
    induction w with
    | nil =>
      intro _ _
      simpa [prod] using one
    | cons j v lower =>
      intro lo len
      by_cases hv : v = []
      · subst v; simp [prod, digit]
      by_cases h : i ∈ j::v
      · obtain ⟨q, hq⟩ := rep i (j::v) h lo len
        rw [eval_reading prev _ lo len q] at hq
        have eq := sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ hx))
        have ev := lower (fun k hk => lo k (List.mem_cons_of_mem j hk))
          (by simp at len; omega)
        rw [show prod (digit u) (j::v) = u [j] * prod (digit u) v by rfl,
            ← ev] at eq ⊢
        exact carry (small [j] (by simp) (by simp at len ⊢; omega))
          (small v hv (by simp at len; omega)) (small (j::v) (by simp) len) eq
      · apply prev _ _ len
        intro k hk
        have hne : k ≠ i := by rintro rfl; exact h hk
        have hk' := lo k hk
        change k.val < n
        have : i.val = n := rfl
        omega

theorem true_reports {a : Fin d → ℤ} {ξ : ℤ} :
    Reports D J (code J ξ a) ξ (prod a) := by
  intro i w _ lo len
  refine ⟨trueQ ξ a i w, ?_⟩
  rw [eval_reading (D := D) (fun _ _ _ => rfl) w lo len]
  ring

end Squares.Digits
