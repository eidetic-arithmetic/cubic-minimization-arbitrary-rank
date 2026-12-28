import Squares.Division

/-!
A common denominator handles both the progression and the sign of an
eventually small remainder. Subtracting one from the integer numerator
for a negative remainder changes the floor exactly on integral classes.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter

theorem floor_residue {d a : ℤ} (hd : 0 < d) {t : ℚ}
    (lo : (a : ℚ) ≤ (d : ℚ) * t) (hi : (d : ℚ) * t < (a : ℚ) + 1) :
    d*⌊t⌋ = a - a%d := by
  have pos : (0 : ℚ) < d := by exact_mod_cast hd
  have e := Int.emod_add_mul_ediv a d
  have h0 := Int.emod_nonneg a hd.ne'
  have h1 := Int.emod_lt_of_pos a hd
  have e' : ⌊t⌋ = a / d := by
    rw [Int.floor_eq_iff]
    constructor
    · apply le_of_mul_le_mul_left _ pos
      refine le_trans ?_ lo
      exact_mod_cast (show d * (a/d) ≤ a by omega)
    · apply lt_of_mul_lt_mul_left _ pos.le
      refine lt_of_lt_of_le hi ?_
      exact_mod_cast (show a + 1 ≤ d * (a/d + 1) by rw [mul_add,mul_one]; omega)
  rw [e']
  omega

theorem poly_residue (a : ℤ[X]) (d x : ℤ) : eval x a % d = eval (x % d) a % d := by
  have h : d ∣ x - x % d := by
    refine ⟨x / d,?_⟩
    have := Int.emod_add_mul_ediv x d
    omega
  exact (Int.modEq_iff_dvd.mpr (h.trans (sub_dvd_eval_sub _ _ a))).symm

structure FloorPlan (p q : ℤ[X]) where
  d : ℤ
  a : ℤ[X]
  pos : 0 < d
  valid : ∀ᶠ x in atTop, d*⌊fracEval p q x⌋ = eval x a - eval (x%d) a % d

theorem floor_plan (p : ℤ[X]) {q : ℤ[X]} (hq : q ≠ 0) : Nonempty (FloorPlan p q) := by
  obtain ⟨D⟩ := divide hq p
  obtain ⟨b,hb⟩ := frac_sign D.r q
  refine ⟨⟨D.d, D.a - C (if b then 1 else 0),D.pos,?_⟩⟩
  filter_upwards [D.proper hq,hb,eventually_ne hq] with x hx hn hq'
  rw [← poly_residue]
  apply floor_residue D.pos <;> rw [D.identity x hq',eval_sub,eval_C,Int.cast_sub] <;>
    rw [abs_lt] at hx <;> cases b <;> simp at hn ⊢ <;> linarith

variable {p q : ℤ[X]}

def FloorPlan.num (F : FloorPlan p q) (r : ℤ) : ℤ[X] := F.a - C (eval r F.a % F.d)

/-- Integrality on the entire class, even before the cutoff. -/
theorem FloorPlan.integral (F : FloorPlan p q) (x : ℤ) :
    F.d ∣ eval x (F.num (x%F.d)) := by
  rw [num,eval_sub,eval_C,← poly_residue]
  refine ⟨eval x F.a / F.d,?_⟩
  have := Int.emod_add_mul_ediv (eval x F.a) F.d
  omega

theorem FloorPlan.affine (F : FloorPlan p q) :
    ∀ᶠ x in atTop, ∀ k : ℤ,
      F.d*(⌊fracEval p q x⌋+k) = eval x (F.num (x%F.d) + C (F.d*k)) := by
  apply F.valid.mono
  intro x hx k
  rw [mul_add,hx,num,eval_add,eval_sub,eval_C,eval_C]

end Squares.One
