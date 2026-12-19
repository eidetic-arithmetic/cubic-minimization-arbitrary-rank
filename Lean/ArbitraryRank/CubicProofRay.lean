import CubicProofGaps

/-! Compile both finite box searches in the direction cover. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical
open PowerSystem


variable {A : Context} {D : Dialect} {m b v u s : A → ℕ} {hm : Knows A m}
  {x y : (p : A) → Space (Fin (m p))}

theorem shortProgram (hu : Knows A u) (hb : Knows A b) (hx : Vector D (Shape.fin hm) x) :
    Says D A (fun p => Short (plane (m p) (u p)) (b p) (x p)) := by
  unfold Short
  refine Says.allZ (Shape.fin hm) hb ?_
  intro B j w hw _ _
  exact (memberProgram (j.known hu) hw).imp
    (((squared hx).pull j).le (squared ((hx.pull j).add hw)))

theorem exZ {P : (p : A) → Space (Fin (m p)) → Prop} (hm : Knows A m) (hb : Knows A b)
    (h : ∀ {B : Context} (j : Pull D B A) (w : (p : B) → Space (Fin (m (j p)))),
      Vector D (Shape.fin (j.known hm)) w → (∀ p, ZedV (w p)) → (∀ p, Box (b (j p)) (w p)) →
      Says D B (fun p => P (j p) (w p))) :
    Says D A (fun p => ∃ w, ZedV w ∧ Box (b p) w ∧ P p w) := by
  refine (Says.allZ (P := fun p w => ¬P p w) (Shape.fin hm) hb
    (fun j w hw hz hi => (h j w hw hz hi).no)).no.congr fun p => ?_
  simp

theorem rayProgram (hv : Knows A v) (hu : Knows A u) (hs : Knows A s) (hb : Knows A b)
    (hx : Vector D (Shape.fin hm) x) (hy : Vector D (Shape.fin hm) y) :
    Says D A (fun p => ∃ w, ZedV w ∧ Box (b p) w ∧ w ∈ plane (m p) (v p) ∧
      w ∉ plane (m p) (u p) ∧ (readSystem D (m p) (s p)).Gap w (y p) (margin (b p) * gauge (x p))) := by
  refine exZ hm hb ?_
  intro B j w hw _ _
  have hgap := gapProgram (j.known hs) hw (hy.pull j)
    (((marginProgram (D := D) hb).mul hx.gauge).pull j)
  exact (memberProgram (j.known hv) hw).both ((memberProgram (j.known hu) hw).no.both hgap)

#print axioms shortProgram
#print axioms exZ
#print axioms rayProgram
end CubicMin.Machine.Powers
