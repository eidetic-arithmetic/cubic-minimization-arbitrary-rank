import CubicExplicitInspection

/-! The lattice tests run uniformly on all rectangular integer maps in the prescribed box. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers
variable {A : Context} {D : Dialect} {n m a b B r k : A → ℕ}
  {ι : A → Type} [∀ p, Fintype (ι p)] {s : Shape A ι} {x y : (p : A) → Space (ι p)}


theorem screen_program (hx : Machine.Vector D s x) (hn : Knows A n) :
    Says D A (fun p => Screen D (n p) (x p)) := by
  unfold Screen
  refine (levels_program hx hn).both (Says.through hn ?_)
  intro C j t ht
  refine (le_program (D := D) (Reads.const 2) ht).imp
    (Says.allZ ((Shape.fin ht).prod (s.atP j)) (j.known hn) ?_)
  intro E l U hU _ _
  exact inspection_program (hm := l.known ht)
    (Machine.Vector.apply (s := s.atP (j.thenDo l)) (t := Shape.fin (l.known ht))
      (X := U) hU (hx.pull (j.thenDo l))) ((j.thenDo l).known hn)

theorem form_zero {I : Type} [Fintype I] (l : Form I) :
    l = 0 ↔ ∀ i, l (unitV i) = 0 := by
  refine ⟨fun h _ => by rw [h];rfl,fun h => entries_zero (funext h)⟩

theorem checks_iff {I J : Type} [Fintype I] (l : J → Form (Option I)) (v : Space (Option I)) :
    Checks (Pivot.added l) v ↔ (∀ i, l i v = 0 → ∀ j, l i (unitV j) = 0) ∧ ∀ j, v j ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun i he => (form_zero _).mp (h (.inl i) he),fun j hj => ?_⟩
    have he := DFunLike.congr_fun (show coord j = 0 from h (.inr j) hj) (unitV j)
    simp [unitV_eq] at he
  rintro ⟨h,h'⟩ (i|j) he
  · exact (form_zero _).mpr (h i he)
  exact (h' j he).elim

variable {hk : Knows A k} {v : (p : A) → Space (Index (k p))}

theorem checks_program (hv : Machine.Vector D (Shape.time hk) v) (hr : Knows A r) :
    Says D A (fun p => Checks (Pivot.added (front D (k p) (r p))) (v p)) := by
  simp only [checks_iff]
  refine Says.both (Says.each hr.succ ?_) ((Shape.time hk).all ?_)
  · intro C j i hi
    refine ((Frames.value (hk := j.known hk) hi (hv.pull j)).eq Expr.zero).imp
      ((Shape.time (j.known hk)).all ?_)
    intro E l u hu
    exact (Frames.value (hk := l.known (j.known hk)) (l.known hi)
      (Machine.Vector.unit (i := u) hu)).eq Expr.zero
  intro C j i hi
  exact (hv j i hi).ne Expr.zero

#print axioms screen_program
#print axioms checks_program
end CubicMin.Explicit
