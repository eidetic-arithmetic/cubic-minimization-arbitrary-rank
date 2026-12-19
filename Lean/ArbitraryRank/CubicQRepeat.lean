import CubicQSigns

/-! Loops of varying length construct real expressions and formulas. Loop invariants hold simultaneously for all parameter values with the same code. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

variable {n : A → ℕ}

theorem Expr.iterate {r : A → ℕ → ℝ} (hn : Seen A n)
    (start : Expr A fun p => r p 0)
    (step : ∀ {B : Zone} (j : Wire B A) (i : B → ℕ), Seen B i → (∀ p, i p < n (j p)) →
        Expr B (fun p => r (j p) (i p)) → Expr B (fun p => r (j p) (i p+1))) :
    Expr A (fun p => r p (n p)) := by
  refine Build.iterate (P := fun p m => rep (A.env p) (r p m)) hn start ?_
  intro B j i v hi hv he hh
  have h : Expr B (fun p => r (j p) (i p)) :=
    ⟨_,hv,fun p => by dsimp only;rw [← j.env];exact hh p⟩
  obtain ⟨w,hw,ew⟩ := step j i hi he h
  exact ⟨_,hw,fun p => by dsimp only;rw [j.env];exact ew p⟩

theorem Says.iterate {r : A → ℕ → Prop} (hn : Seen A n)
    (start : Says A fun p => r p 0)
    (step : ∀ {B : Zone} (j : Wire B A) (i : B → ℕ), Seen B i → (∀ p, i p < n (j p)) →
        Says B (fun p => r (j p) (i p)) → Says B (fun p => r (j p) (i p+1))) :
    Says A (fun p => r p (n p)) :=
  Expr.iterate (r := fun p i => RealQE.flag (r p i)) hn start step

theorem Expr.nat (hn : Seen A n) : Expr A (fun p => (n p : ℝ)) :=
  iterate (r := fun _ i => (i:ℝ)) hn (zero.congr fun _ => Nat.cast_zero.symm)
    fun _ _ _ _ h => (h.add one).congr fun _ => (Nat.cast_succ _).symm

theorem Expr.two : Expr A (fun _ => 2) :=
  (one.add one).congr fun _ => one_add_one_eq_two

theorem Expr.pow {f : A → ℝ} (h : Expr A f) (hn : Seen A n) :
    Expr A (fun p => f p ^ n p) :=
  iterate (r := fun p i => f p ^ i) hn (one.congr fun _ => (pow_zero _).symm)
    fun j _ _ _ h' => (h'.mul (h.pull j)).congr fun _ => (pow_succ ..).symm

theorem Expr.sum {f : A → ℕ → ℝ} (hn : Seen A n)
    (body : ∀ {B : Zone} (j : Wire B A) (i : B → ℕ), Seen B i → (∀ p, i p < n (j p)) →
      Expr B (fun p => f (j p) (i p))) :
    Expr A (fun p => ∑ i ∈ Finset.range (n p), f p i) := by
  refine iterate (r := fun p k => ∑ i ∈ Finset.range k, f p i) hn
    (zero.congr fun _ => by simp) ?_
  intro B j i hi he h
  exact (h.add (body j i hi he)).congr fun p => (Finset.sum_range_succ ..).symm

theorem Says.yes : Says A (fun _ => True) :=
  Expr.one.congr fun _ => (RealQE.flag_true trivial).symm

theorem Says.known {b : A → Bool} (h : Seen A b) : Says A (fun p => b p = true) := by
  have v : Seen A (fun p => bif b p then 1 else (0:ℕ)) := h.ite (Reads.const 1) (Reads.const 0)
  exact (Expr.nat v).pos.congr fun p => by cases b p <;> simp

theorem Says.each {P : A → ℕ → Prop} (hn : Seen A n)
    (body : ∀ {B : Zone} (j : Wire B A) (i : B → ℕ), Seen B i → (∀ p, i p < n (j p)) →
      Says B (fun p => P (j p) (i p))) :
    Says A (fun p => ∀ i < n p, P p i) := by
  refine iterate (r := fun p k => ∀ i < k, P p i) hn (yes.congr fun _ => by simp) ?_
  intro B j i hi he h
  exact (h.and (body j i hi he)).congr fun _ => Nat.forall_lt_succ_right.symm

theorem Says.some {P : A → ℕ → Prop} (hn : Seen A n)
    (body : ∀ {B : Zone} (j : Wire B A) (i : B → ℕ), Seen B i → (∀ p, i p < n (j p)) →
      Says B (fun p => P (j p) (i p))) :
    Says A (fun p => ∃ i < n p, P p i) := by
  refine (each (P := fun p i => ¬ P p i) hn (fun j i hi he =>
    (body j i hi he).no)).no.congr fun _ => by simp

#print axioms Expr.iterate
#print axioms Expr.sum
#print axioms Says.each
end CubicMin.Machine.QE
