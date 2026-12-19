import CubicRealEnds
import Mathlib.FieldTheory.AlgebraicClosure

/-! Real arithmetic expressions with algebraic constants and a
sign operation. The semantic index is the function computed on the
free real coordinates. Boolean predicates use 0 and 1. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE

abbrev Env (Γ : Type) := Γ → ℝ
abbrev base := algebraicClosure ℚ ℝ
abbrev Coeff := ↥base

inductive Code {Γ : Type} : (Env Γ → ℝ) → Type where
  | var (i : Γ) : Code (fun y => y i)
  | lit (x : ℝ) (h : x ∈ base) : Code (fun _ => x)
  | add {f g} (a : Code f) (b : Code g) : Code (fun y => f y + g y)
  | sub {f g} (a : Code f) (b : Code g) : Code (fun y => f y - g y)
  | mul {f g} (a : Code f) (b : Code g) : Code (fun y => f y * g y)
  | inv {f} (a : Code f) : Code (fun y => (f y)⁻¹)
  | sign {f} (a : Code f) : Code (fun y => sg (f y))

def flag (p : Prop) : ℝ := by classical exact if p then 1 else 0
theorem flag_true {p} (h : p) : flag p = 1 := by simp [flag,h]
theorem flag_false {p} (h : ¬p) : flag p = 0 := by simp [flag,h]
theorem flag_pos {p} : 0 < flag p ↔ p := by by_cases h : p <;> simp [flag,h]
abbrev Test {Γ : Type} (p : Env Γ → Prop) := Code (fun y => flag (p y))

variable {Γ Δ : Type} {f g : Env Γ → ℝ} {p q : Env Γ → Prop}

namespace Code

def congr (a : Code f) (he : ∀ y, f y = g y) : Code g := funext he ▸ a
def zero : Code (fun _ : Env Γ => 0) := lit 0 base.zero_mem
def one : Code (fun _ : Env Γ => 1) := lit 1 base.one_mem
def two : Code (fun _ : Env Γ => 2) := lit 2 (by simp)
def nat (n : ℕ) : Code (fun _ : Env Γ => (n : ℝ)) := lit _ (base.natCast_mem n)
def neg (a : Code f) : Code (fun y => -f y) := (zero.sub a).congr fun _ => zero_sub _
def div (a : Code f) (b : Code g) : Code (fun y => f y / g y) :=
  (a.mul b.inv).congr fun _ => (div_eq_mul_inv ..).symm
def pow (a : Code f) : ∀ n : ℕ, Code (fun y => f y ^ n)
  | 0 => one.congr fun _ => (pow_zero _).symm
  | n+1 => ((a.pow n).mul a).congr fun _ => (pow_succ ..).symm

def abs (a : Code f) : Code (fun y => |f y|) := by
  refine (a.sign.mul a).congr fun y => ?_
  rcases lt_trichotomy (f y) 0 with h|h|h
  · rw [sg_neg h,abs_of_neg h,neg_one_mul]
  · simp [h]
  · rw [sg_pos h,abs_of_pos h,one_mul]

def pos (a : Code f) : Test (fun y => 0 < f y) := by
  refine (((a.sign.mul a.sign).add a.sign).div two).congr fun y => ?_
  rcases lt_trichotomy (f y) 0 with h|h|h
  · rw [sg_neg h,flag_false h.not_gt];norm_num
  · simp [h,flag]
  · rw [sg_pos h,flag_true h];norm_num

def vanishes (a : Code f) : Test (fun y => f y = 0) := by
  refine (one.sub (a.sign.mul a.sign)).congr fun y => ?_
  by_cases h : f y = 0
  · simp [h,flag]
  · rw [sg_square h,flag_false h,sub_self]

def rename (a : Code f) (j : Γ → Δ) : Code (fun y => f (y ∘ j)) := by
  induction a with
  | var i => exact var (j i)
  | lit x h => exact lit x h
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | inv _ a => exact a.inv
  | sign _ a => exact a.sign

end Code
namespace Test

def congr (a : Test p) (he : ∀ y, p y ↔ q y) : Test q :=
  Code.congr a fun y => congrArg flag (propext (he y))

def both (a : Test p) (b : Test q) : Test (fun y => p y ∧ q y) := by
  refine Code.congr (a.mul b) fun y => ?_
  by_cases h : p y
  · rw [flag_true h,one_mul]
    exact congrArg flag (propext (and_iff_right h).symm)
  · rw [flag_false h,zero_mul,flag_false (fun t => h t.1)]

def neg (a : Test p) : Test (fun y => ¬ p y) := by
  refine Code.congr (Code.one.sub a) fun y => ?_
  by_cases h : p y <;> simp [flag,h]

def either (a : Test p) (b : Test q) : Test (fun y => p y ∨ q y) :=
  Test.congr (neg (both (neg a) (neg b))) fun _ => by tauto

def branch (a : Test p) (b : Code f) (c : Code g) [DecidablePred p] :
    Code (fun y => if p y then f y else g y) := by
  refine Code.congr ((a.mul b).add ((neg a).mul c)) fun y => ?_
  by_cases h : p y <;> simp [flag,h]

def yes : Test (fun _ : Env Γ => True) := Code.congr Code.one fun _ => (flag_true trivial).symm
def no : Test (fun _ : Env Γ => False) := Code.congr Code.zero fun _ => (flag_false id).symm

end Test

#print axioms Code.pos
end CubicMin.RealQE
