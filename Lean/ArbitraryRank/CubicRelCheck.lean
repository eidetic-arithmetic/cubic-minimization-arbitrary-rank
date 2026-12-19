import CubicRelProgram

/-! Quantified verifier for any computably indexed family of characters. Its one-sided completeness is eventual in the search cutoff. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois



variable {D : Dialect} {A : Context} {b : A → ℕ}
  {ι κ : A → Type} [∀ p, Fintype (ι p)] [∀ p, Fintype (κ p)]
  {x : (p : A) → κ p → ι p → ℝ*}

theorem testProgram (hb : Knows A b)
    (hn : Knows A (fun p => Fintype.card (ι p))) (hm : Knows A (fun p => Fintype.card (κ p)))
    (h : ∀ {B : Context} (j : Pull D B A) (u d a : B → ℕ), Knows B u → Knows B d → Knows B a →
      Says D B (fun p => ∀ l i, Equation (u p) (d p) (series (a p)) (x (j p) l i))) :
    Says D A (fun p => Test (x p) (b p)) := by
  unfold Test
  refine Says.existsThrough hb ?_
  intro B j u hu
  refine Says.existsThrough (j.known hb) ?_
  intro C k d hd
  let t := j.thenDo k
  refine Says.existsThrough (t.known hb) ?_
  intro E l a ha
  let r := t.thenDo l
  have hu' := l.known (k.known hu)
  have hd' := l.known hd
  have hp := (Expr.nat (D := D) hu').pos
  have he := h r _ _ _ hu' hd' ha
  have hl := limitProgram (D := D) hu' hd' (r.known hn) (r.known hm) ha
  refine (hp.both (he.both (hl.le (Expr.nat (r.known hb))))).congr fun p => ?_
  simp only [Nat.cast_pos,Nat.cast_le]
  rfl

#print axioms testProgram
end CubicMin.Machine.Relation
