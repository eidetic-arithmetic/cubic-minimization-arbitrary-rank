import CubicExplicitScreenProgram

/-! Compile the dual vector and all termwise constraints. Coordinate rows and the original rows use separate blocks of bound variables. -/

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


theorem weight_eval {I J : Type} [Fintype I] [Fintype J] (l : J → Form (Option I))
    (a : Space J) (b : Space (Option I)) (j : Option I) :
    Pivot.entries (weighted (added l) (Sum.elim a b)) j =
      (∑ i, a i * l i (unitV j)) + b j := by
  rw [Pivot.entries,weighted,LinearMap.sum_apply,Fintype.sum_sum_type]
  simp only [LinearMap.smul_apply,smul_eq_mul,added,Sum.elim_inl,Sum.elim_inr,coord_apply,
    unitV_eq,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem dual_program (hu : Machine.Vector D (Shape.fin hr.succ) u)
    (hw : Machine.Vector D (Shape.time hk) w) :
    Machine.Vector D (Shape.time hk) (fun p =>
      Pivot.entries (weighted (added (front D (k p) (r p))) (Sum.elim (u p) (w p)))) := by
  intro C j i hi
  simp only [weight_eval]
  refine Expr.add (Expr.sum (j.known hr.succ) ?_) (hw j i hi)
  intro E l t ht
  exact (hu (j.thenDo l) t ht).mul (Frames.value (hk := (j.thenDo l).known hk) ht
    (Machine.Vector.unit (i := fun p => i (l p)) (hi.pull l)))

theorem price_program (hk : Knows A k) (hr : Knows A r) (hm : Knows A m) :
    Expr D A (fun p => (C (Fin (r p+1) ⊕ Index (k p)))^(m p)) := by
  have hc := hr.succ.add hk.succ
  refine (((Expr.nat (D := D) (Reads.const 2)).pow hc).pow hm).congr ?_
  intro p
  simp [C,Fintype.card_sum,Index]

theorem cheap_program (hv : Machine.Vector D (Shape.time hk) v)
    (hu : Machine.Vector D (Shape.fin hr.succ) u) (hw : Machine.Vector D (Shape.time hk) w)
    (hm : Knows A m) :
    Says D A (fun p => Cheap (added (front D (k p) (r p))) (v p) (Sum.elim (u p) (w p)) (m p)) := by
  simp only [Cheap,Sum.forall,Sum.elim_inl,Sum.elim_inr,added,coord_apply]
  have hh := price_program (D := D) hk hr hm
  refine Says.both (Says.each hr.succ ?_) ((Shape.time hk).all ?_)
  · intro C j i hi
    have he := Frames.value (hk := j.known hk) hi (hv.pull j)
    exact ((((hu j i hi).mul he).abs.pow (j.known hm)).mul (hv.gauge.pull j)).le (hh.pull j)
  intro C j i hi
  exact ((((hw j i hi).mul (hv j i hi)).abs.pow (j.known hm)).mul (hv.gauge.pull j)).le (hh.pull j)

#print axioms dual_program
#print axioms cheap_program
end CubicMin.Explicit
