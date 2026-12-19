import CubicExplicitDualProgram

/-! Compile the complete real test with separate primal and dual quantifiers. Search stops on every dimension and every finite prefix. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers
variable {A : Context} {D : Dialect} {n m a b B r k : A → ℕ}
open Pivot Pivot.ScaleRows
variable {hk : Knows A k} {hr : Knows A r} {v w : (p : A) → Space (Index (k p))}
  {u : (p : A) → Space (Fin (r p+1))}


theorem split_quant {I J : Type} (P : Space (I ⊕ J) → Prop) :
    (∀ v, StdV v → P v) ↔ (∀ a : Space I, StdV a → ∀ b : Space J, StdV b → P (Sum.elim a b)) := by
  constructor
  · intro h a ha b hb
    apply h
    rintro (i|j)
    · exact ha i
    exact hb j
  intro h v hv
  have he : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
  exact he ▸ h (v ∘ Sum.inl) (fun i => hv _) (v ∘ Sum.inr) (fun j => hv _)

theorem guard_program (hv : Machine.Vector D (Shape.time hk) v) (hr : Knows A r)
    (hm : Knows A m) (hn : Knows A n) :
    Says D A (fun p => Guard D (added (front D (k p) (r p))) (m p) (n p) (v p)) := by
  unfold Guard
  simp only [split_quant]
  refine Says.allV (Shape.fin hr.succ) ?_
  intro C j a ha _
  refine Says.allV (Shape.time (j.known hk)) ?_
  intro E g b hb _
  let t := j.thenDo g
  have h₁ := cheap_program (hr := t.known hr) (hk := t.known hk) (hv.pull t)
    (ha.pull g) hb (t.known hm)
  have h₂ := dual_program (hr := t.known hr) (hk := t.known hk) (ha.pull g) hb
  exact h₁.imp ((screen_program h₂ (t.known hn)).imp (h₂.eq Machine.Vector.zero))

theorem trial_program (D : Dialect) (hk : Knows A k) (hr : Knows A r) (hn : Knows A n) :
    Says D A (fun p => FrameTrial D (k p) (r p) (n p)) := by
  unfold FrameTrial Trial
  have he := ((Expr.nat (D := D) hk).eq Expr.zero).congr
    (Q := fun p => k p = 0) fun _ => Nat.cast_eq_zero
  refine he.either (Says.allV (Shape.time hk) ?_)
  intro C j x hx _
  have hx' : Machine.Vector D (Shape.time (j.known hk)) x := hx
  have hn' := j.known hn
  have hr' := j.known hr
  exact (free_program hx hn').imp ((screen_program hx hn').imp
    ((checks_program hx' hr').both (guard_program hx' hr' (hr'.succ.mul (Reads.const 2)) hn')))

theorem trial_table (D : Dialect) :
    ∃ f : ℕ × ℕ → ℕ, Computable f ∧ ∀ p, FrameTrial D p.1 p.2 (f p) := by
  refine find_table (R := D) (P := fun p : ℕ × ℕ => FrameTrial D p.1 p.2) ?_
    (fun p => frame_trial_exists D _ _)
  have h := know_id ((ℕ × ℕ) × ℕ)
  exact trial_program D h.fst.fst h.fst.snd h.snd

#print axioms trial_table
end CubicMin.Explicit
