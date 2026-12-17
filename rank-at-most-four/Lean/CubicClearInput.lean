import CubicIntegerJets
import Mathlib.Data.Nat.Size

/-! Clear each rational sparse coefficient with a common positive multiplier.
    All magnitude exponents are charged to actual binary input fields. -/
namespace CubicClearInput
open CubicPolyhedra CubicIntegerJets
variable {n : ℕ}
def fields : Objective n → ℕ
  | [] => 0 | t::ts => t.1.num.natAbs.size+t.1.den.size+fields ts
def inputWidth (f : Objective n) := fields f+f.length.size
def denom (f : Objective n) := (f.map (fun t => t.1.den)).prod
def clear : Objective n → Input n
  | [] => []
  | t::ts => (t.1.num*(denom ts:ℤ),t.2)::(clear ts).map (fun u => ((t.1.den:ℤ)*u.1,u.2))
theorem denominator_pos (f : Objective n) : 0<denom f := by
  induction f with | nil => simp [denom] | cons t ts ih => exact Nat.mul_pos t.1.den_pos ih
theorem cleared_length (f : Objective n) : (clear f).length=f.length := by induction f <;> simp_all [clear]
theorem denominator_bound (f : Objective n) : denom f≤2^fields f := by
  induction f with
  | nil => simp [denom,fields]
  | cons t ts ih =>
    change t.1.den*denom ts≤_
    have h := Nat.mul_le_mul (Nat.lt_size_self t.1.den).le ih
    rw [←pow_add] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by change _≤t.1.num.natAbs.size+t.1.den.size+fields ts; omega))
theorem coefficient_bound (f : Objective n) : ∀ t∈clear f,|t.1|≤(2:ℤ)^fields f := by
  induction f with
  | nil => simp [clear]
  | cons t ts ih =>
    have den : (denom ts:ℤ)≤(2:ℤ)^fields ts := by exact_mod_cast denominator_bound ts
    have num : |t.1.num|≤(2:ℤ)^t.1.num.natAbs.size := by
      rw [←Int.natCast_natAbs]; exact_mod_cast (Nat.lt_size_self t.1.num.natAbs).le
    have head : (t.1.den:ℤ)≤(2:ℤ)^t.1.den.size := by exact_mod_cast (Nat.lt_size_self t.1.den).le
    intro v hv
    rcases List.mem_cons.mp hv with e|e
    · subst v; change |t.1.num*(denom ts:ℤ)|≤_
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (denom ts) : (0:ℤ)≤denom ts)]
      have h := mul_le_mul num den (Nat.cast_nonneg _) (by positivity)
      rw [←pow_add] at h
      exact h.trans (pow_le_pow_right₀ (by decide) (by change _≤t.1.num.natAbs.size+t.1.den.size+fields ts; omega))
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp e
      change |(t.1.den:ℤ)*u.1|≤_
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have h := mul_le_mul head (ih u hu) (abs_nonneg _) (by positivity)
      rw [←pow_add] at h
      exact h.trans (pow_le_pow_right₀ (by decide) (by change _≤t.1.num.natAbs.size+t.1.den.size+fields ts; omega))

theorem scale_eval (f : Input n) (D : ℤ) (x : Point n) :
    evalZ (f.map (fun t => (D*t.1,t.2))) x=D*evalZ f x := by
  induction f with
  | nil => simp [evalZ]
  | cons t ts ih =>
    change D*t.1*mon x t.2+evalZ _ x=D*(t.1*mon x t.2+evalZ ts x); rw [ih]; ring
theorem evaluate_clear (f : Objective n) (x : Point n) :
    evaluate (objective (clear f)) x=(denom f:ℚ)*evaluate f x := by
  rw [←correct_eval]
  induction f with
  | nil => simp [clear,evalZ,evaluate,denom]
  | cons t ts ih =>
    have rat : (t.1.num:ℚ)=(t.1.den:ℚ)*t.1 := by
      have eq := (div_eq_iff (show (t.1.den:ℚ)≠0 by exact_mod_cast t.1.den_nz)).mp (Rat.num_div_den t.1)
      simpa [mul_comm] using eq
    have m : (mon x t.2:ℚ)=t.2.eval x := by cases t.2 <;> simp [mon,Monomial.eval]
    change ((t.1.num*(denom ts:ℤ)*mon x t.2+evalZ ((clear ts).map (fun u => ((t.1.den:ℤ)*u.1,u.2))) x:ℤ):ℚ)=
      ((t.1.den*denom ts:ℕ):ℚ)*(t.1*t.2.eval x+evaluate ts x)
    rw [scale_eval]; push_cast; rw [ih,rat,m]; ring

theorem cleared_bounds (f : Objective n) : (clear f).length≤2^inputWidth f ∧ ∀ t∈clear f,|t.1|≤(2:ℤ)^inputWidth f := by
  constructor
  · rw [cleared_length]; exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by unfold inputWidth; omega))
  · intro t ht; exact (coefficient_bound f t ht).trans (pow_le_pow_right₀ (by decide) (by unfold inputWidth; omega))
end CubicClearInput

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicClearInput.denominator_pos,
    `CubicClearInput.cleared_length,
    `CubicClearInput.denominator_bound,
    `CubicClearInput.coefficient_bound,
    `CubicClearInput.scale_eval,
    `CubicClearInput.evaluate_clear,
    `CubicClearInput.cleared_bounds]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
