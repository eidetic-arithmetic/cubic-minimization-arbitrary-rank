import CubicProgram
import CubicLatticeProgram
import CubicEscapeTests

/-! Uniform real formulas for every restricted cone, its cubic and quadratic signs, and returns. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

theorem Expr.two : Expr D A (fun _ => (2:ℝ*)) := Expr.const (RatVal.alg ⟨2,by norm_num⟩)
theorem Expr.three : Expr D A (fun _ => (3:ℝ*)) := Expr.const (RatVal.alg ⟨3,by norm_num⟩)

namespace Program
variable (q : Program A) {k : A → ℕ} {hk : Knows A k} {s : (p : A) → Slice (q.n p) (k p)}
  {v w u : (p : A) → Space (Fin (k p))}

theorem cone (h : Affine D q.hn hk s) (hv : Vector D (Shape.fin hk) v) :
    Says D A (fun p => ((s p).model (q.input p)).K (v p)) := by
  refine (q.walls.all (P := fun p i => 0 ≤ (s p).normal (q.face p i) (v p)) ?_).congr ?_
  · intro B j _ hi
    exact Expr.zero.le ((q.pull j).form hi ((h.linear hv).pull j))
  intro p
  refine ⟨fun he i => he i.val,?_⟩
  intro he i
  by_cases hh : (s p).normal (q.face p i) = 0
  · rw [hh];exact le_rfl
  exact he ⟨i,hh⟩

theorem cubic (h : Affine D q.hn hk s) (hv : Vector D (Shape.fin hk) v)
    (hw : Vector D (Shape.fin hk) w) (hu : Vector D (Shape.fin hk) u) :
    Expr D A (fun p => ((s p).model (q.input p)).B (v p) (w p) (u p)) :=
  q.tri (h.linear hv).hor (h.linear hw).hor (h.linear hu).hor

theorem quadratic (h : Affine D q.hn hk s) (hv : Vector D (Shape.fin hk) v)
    (hw : Vector D (Shape.fin hk) w) :
    Expr D A (fun p => ((s p).model (q.input p)).A (v p) (w p)) :=
  Expr.three.mul (q.tri h.origin.aff (h.linear hv).hor (h.linear hw).hor)

theorem linear (h : Affine D q.hn hk s) (hv : Vector D (Shape.fin hk) v) :
    Expr D A (fun p => ((s p).model (q.input p)).L (v p)) :=
  Expr.three.mul (q.tri h.origin.aff h.origin.aff (h.linear hv).hor)

theorem g (h : Affine D q.hn hk s) (hv : Vector D (Shape.fin hk) v)
    (hw : Vector D (Shape.fin hk) w) :
    Expr D A (fun p => ((s p).model (q.input p)).g (v p) (w p)) :=
  ((Expr.three.mul (q.cubic h hv hw hw)).add (Expr.two.mul (q.quadratic h hv hw))).add
    (q.linear h hv)

theorem radical (h : Affine D q.hn hk s) (hv : Vector D (Shape.fin hk) v) :
    Says D A (fun p => ∀ z, ((s p).model (q.input p)).B (v p) (v p) z = 0) := by
  refine ((Shape.fin hk).all (P := fun p i =>
    ((s p).model (q.input p)).B (v p) (v p) (unitV i) = 0) ?_).congr ?_
  · intro B j _ hi
    exact ((q.pull j).cubic (h.pull j) (hv.pull j) (hv.pull j) (Vector.unit hi)).eq Expr.zero
  intro p
  refine ⟨?_,fun e i => e _⟩
  intro e z
  rw [Form.expand]
  exact Finset.sum_eq_zero fun i _ => by rw [e,mul_zero]

theorem direction (h : Affine D q.hn hk s) (hv : Vector D (Shape.fin hk) v) :
    Says D A (fun p => ((s p).model (q.input p)).Dir (v p)) :=
  (q.cone h hv).both ((q.radical h hv).both ((q.quadratic h hv hv).eq Expr.zero))

theorem returns (h : Affine D q.hn hk s) (hv : Vector D (Shape.fin hk) v) :
    Says D A (fun p => ((s p).model (q.input p)).Returns (v p)) := by
  refine Says.allV (Shape.fin hk) (P := fun p d => ((s p).model (q.input p)).Dir d →
    0 ≤ ((s p).model (q.input p)).g d (v p)) ?_
  intro B j _ hd _
  exact ((q.pull j).direction (h.pull j) hd).imp
    (Expr.zero.le ((q.pull j).g (h.pull j) hd (hv.pull j)))

theorem leading (h : Affine D q.hn hk s) :
    Says D A (fun p => ((s p).model (q.input p)).Leading) := by
  refine Says.allV (Shape.fin hk) (P := fun p x =>
    ((s p).model (q.input p)).K x → 0 ≤ ((s p).model (q.input p)).C x ∧
    (((s p).model (q.input p)).C x = 0 → 0 ≤ ((s p).model (q.input p)).Q x)) ?_
  intro B j _ hx _
  have hc := (q.pull j).cubic (h.pull j) hx hx hx
  exact ((q.pull j).cone (h.pull j) hx).imp ((Expr.zero.le hc).both ((hc.eq Expr.zero).imp
    (Expr.zero.le ((q.pull j).quadratic (h.pull j) hx hx))))

end Program

#print axioms Program.returns
#print axioms Program.leading
end CubicMin.Machine
