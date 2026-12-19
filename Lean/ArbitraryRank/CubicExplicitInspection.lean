import CubicExplicitBoxProgram

/-! Quantifier-elimination programs for the joint coefficient certificate, duality and the product inequality on a chosen projection. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers
variable {A : Context} {D : Dialect} {n m a b B r k : A → ℕ}


theorem array_row {hm : Knows A m} {i : ∀ p, Fin (m p)} (ha : Knows A a) (hi : Idx i) :
    Machine.Vector D (Shape.fin hm) (fun p => array D (m p) (m p) (a p) (i p)) :=
  fun ⦃_⦄ j t ht => arrayExpr (j.known ha) (i := fun p => i (j p)) (t := t) (j.known hi) ht

theorem twin_program (hm : Knows A m) (ha : Knows A a) (hb : Knows A b) :
    Says D A (fun p => Twin (array D (m p) (m p) (a p)) (array D (m p) (m p) (b p))) := by
  unfold Twin
  refine Says.each hm ?_
  intro C j i hi
  refine Says.each (j.known hm) ?_
  intro E t w hw
  let l := j.thenDo t
  have hi' : (Shape.fin (l.known hm)).Slot (fun p => i (t p)) := t.known hi
  have he := Shape.Slot.same (D := D) hi' hw
  have hv := dot_program (D := D)
    (array_row (hm := l.known hm) (i := fun p => i (t p)) (l.known ha) (t.known hi))
    (array_row (i := w) (l.known hb) hw)
  exact (hv.eq (he.ite Expr.one Expr.zero)).congr fun p => by
    dsimp only [l,Pull.thenDo]
    by_cases e : i (t p) = w p <;> simp [e] <;> rfl

theorem array_equations {u d q : A → ℕ} (hm : Knows A m) (ha : Knows A a)
    (hu : Knows A u) (hd : Knows A d) (hq : Knows A q) :
    Says D A (fun p => ∀ i t, Relation.Equation (u p) (d p) (Relation.series (q p))
        (array D (m p) (m p) (a p) i t)) := by
  refine Says.each hm ?_
  intro C j i hi
  refine Says.each (j.known hm) ?_
  intro E t w hw
  let l := j.thenDo t
  exact Relation.equationProgram (l.known hu) (l.known hd) (l.known hq)
    (arrayExpr (i := fun p => i (t p)) (t := w) (l.known ha) (t.known hi) hw)

theorem joined_program (hm : Knows A m) (ha : Knows A a) (hb : Knows A b)
    (hB : Knows A B) :
    Says D A (fun p => certifiedArray
      (joined (array D (m p) (m p) (a p)) (array D (m p) (m p) (b p))) (B p)) := by
  refine certified_program hB ?_
  intro C j u d q hu hd hq
  exact ((array_equations (D := D) (j.known hm) (j.known ha) hu hd hq).both
    (array_equations (j.known hm) (j.known hb) hu hd hq)).congr fun _ => by
      rw [Sum.forall]
      rfl

variable {hm : Knows A m} {x : (p : A) → Space (Fin (m p))}

theorem product_program (hx : Machine.Vector D (Shape.fin hm) x) (ha : Knows A a) :
    Expr D A (fun p => product (array D (m p) (m p) (a p)) (x p)) := by
  unfold product
  refine Expr.prod hm ?_
  intro C j i hi
  exact dot_program (array_row (hm := j.known hm) (i := i) (j.known ha) hi) (hx.pull j)

theorem inspection_program (hx : Machine.Vector D (Shape.fin hm) x) (hr : Knows A r) :
    Says D A (fun p => Inspection D (r p) (x p)) := by
  unfold Inspection
  refine Says.through hr ?_
  intro C i u hu
  refine Says.through (i.known hr) ?_
  intro E j v hv
  refine Says.through ((i.thenDo j).known hr) ?_
  intro F k c hc
  refine Says.through (((i.thenDo j).thenDo k).known hr) ?_
  intro G l e he
  let t := ((i.thenDo j).thenDo k).thenDo l
  have ha := ((j.thenDo k).thenDo l).known hu
  have hb := (k.thenDo l).known hv
  have hm' := t.known hm
  have ht := twin_program (D := D) hm' ha hb
  have hg := joined_program (D := D) hm' ha hb (l.known hc)
  have hL := arch_program (l.known hc) (Shape.fin hm').cardinal he
  have hx' : Machine.Vector D (Shape.fin hm') (fun p => x (t p)) := hx.pull t
  exact ht.imp (hg.imp ((free_program hx' hL).imp ((hx'.eq Machine.Vector.zero).no.imp
    (Expr.one.lt ((((product_program hx' ha).abs).pow he.succ).mul hx'.gauge)))))

#print axioms inspection_program
end CubicMin.Explicit
