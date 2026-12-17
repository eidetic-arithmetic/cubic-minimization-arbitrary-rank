import CubicShortKernel
import CubicPolyhedra
import CubicDifferences
import TernarySlices

namespace CubicIntegerJets
open CubicPolyhedra TernarySlices CubicDifferences
variable {n : ℕ}
abbrev Input (n : ℕ) := List (ℤ × Monomial n)
def objective (f : Input n) : Objective n := f.map fun t => ((t.1:ℚ),t.2)
def mon (x : Point n) : Monomial n → ℤ
  | .constant => 1 | .linear i => x i | .quadratic i j => x i*x j | .cubic i j k => x i*x j*x k
def evalZ (f : Input n) (x : Point n) := (f.map fun t => t.1*mon x t.2).sum

theorem correct_eval (f : Input n) (x : Point n) : (evalZ f x:ℚ)=evaluate (objective f) x := by
  have each (m : Monomial n) : (mon x m:ℚ)=m.eval x := by cases m <;> simp [mon,Monomial.eval]
  induction f with
  | nil => simp [evalZ,objective,evaluate]
  | cons t ts ih =>
    change ((t.1*mon x t.2+evalZ ts x:ℤ):ℚ)=(t.1:ℚ)*t.2.eval x+evaluate (objective ts) x
    rw [Int.cast_add,Int.cast_mul,each,ih]

def eight (g : Point n → ℤ) (u v w : Point n) :=
  ((g (u+v+w)-g (u+v))-(g (u+w)-g u))-((g (v+w)-g v)-(g w-g 0))
def coeff (f : Input n) (i j k : Fin n) := eight (evalZ f) (axisZ i) (axisZ j) (axisZ k)

theorem eval_bound (f : Input n) (S : ℕ) (hs : ∀ t∈f,|t.1|≤(2:ℤ)^S) (x : Point n)
    (hx : ∀ i,|x i|≤3) : |evalZ f x|≤(f.length:ℤ)*(27*2^S) := by
  have mono (m : Monomial n) : |mon x m|≤27 := by
    have two (i j : Fin n) : |x i*x j|≤9 := by rw [abs_mul]; exact mul_le_mul (hx _) (hx _) (abs_nonneg _) (by norm_num)
    cases m with
    | constant => norm_num [mon]
    | linear i => exact (hx i).trans (by norm_num)
    | quadratic i j => exact (two i j).trans (by norm_num)
    | cubic i j k => change |x i*x j*x k|≤27; rw [abs_mul]; exact mul_le_mul (two i j) (hx k) (abs_nonneg _) (by norm_num)
  induction f with
  | nil => simp [evalZ]
  | cons t ts ih =>
    have step : |t.1*mon x t.2|≤2^S*27 := by rw [abs_mul]; exact mul_le_mul (hs _ List.mem_cons_self) (mono _) (abs_nonneg _) (by positivity)
    have hts := ih (fun a ha => hs _ (List.mem_cons_of_mem _ ha))
    change |t.1*mon x t.2+evalZ ts x|≤_
    apply (abs_add_le ..).trans; simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith only [step,hts]

theorem coeff_bound (f : Input n) (S : ℕ) (hs : ∀ t∈f,|t.1|≤(2:ℤ)^S) (i j k : Fin n) :
    |coeff f i j k|≤216*f.length*2^S := by
  let u := axisZ i; let v := axisZ j; let w := axisZ k
  have small (a b c : Fin n) (x : Fin n) : |(axisZ a+axisZ b+axisZ c) x|≤3 ∧ |(axisZ a+axisZ b) x|≤3 ∧ |axisZ a x|≤3 := by
    simp only [axisZ,Pi.add_apply]; split_ifs <;> norm_num
  have h₁ := eval_bound f S hs (u+v+w) (fun x => (small i j k x).1)
  have h₂ := eval_bound f S hs (u+v) (fun x => (small i j k x).2.1)
  have h₃ := eval_bound f S hs (u+w) (fun x => (small i k k x).2.1)
  have h₄ := eval_bound f S hs u (fun x => (small i i i x).2.2)
  have h₅ := eval_bound f S hs (v+w) (fun x => (small j k k x).2.1)
  have h₆ := eval_bound f S hs v (fun x => (small j j j x).2.2)
  have h₇ := eval_bound f S hs w (fun x => (small k k k x).2.2)
  have h₈ := eval_bound f S hs 0 (by intro x; norm_num)
  have D {a b K : ℤ} (ha : |a|≤K) (hb : |b|≤K) : |a-b|≤K+K := (abs_sub _ _).trans (add_le_add ha hb)
  exact (D (D (D h₁ h₂) (D h₃ h₄)) (D (D h₅ h₆) (D h₇ h₈))).trans_eq (by ring)

theorem data_bound (f : Input n) (S : ℕ) (hs : ∀ t∈f,|t.1|≤(2:ℤ)^S) (hm : f.length≤2^S) (i j k : Fin n) :
    |coeff f i j k|≤(2:ℤ)^(2*S+8) := by
  have hh : (f.length:ℤ)≤2^S := by exact_mod_cast hm
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℤ)≤216)) (by positivity : (0:ℤ)≤2^S)
  apply (coeff_bound f S hs ..).trans (h.trans ?_)
  rw [show 2*S+8=S+S+8 by omega,pow_add,pow_add]; norm_num; nlinarith only [sq_nonneg ((2:ℤ)^S)]
end CubicIntegerJets

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicIntegerJets.correct_eval,
    `CubicIntegerJets.eval_bound,
    `CubicIntegerJets.coeff_bound,
    `CubicIntegerJets.data_bound]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
