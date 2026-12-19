import CubicProofRelationProgram
import CubicProofEvaluate

/-! Testing membership of logarithmic images and comparing two exponentials at bounded grid points. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {v c r s : A → ℕ}

theorem part_exp {m v : ℕ} {x : Space (Fin m)} (h : StdV x) :
    PositivePart (plane m v) (exponentiate x) ↔ x ∈ plane m v := by
  refine ⟨?_,fun hx => ⟨x,hx,h,rfl⟩⟩
  rintro ⟨y,hy,-,he⟩
  have hyx : y = x := funext fun i => exponential_strict.injective (congrFun he i)
  exact hyx ▸ hy

namespace Data
variable (q : Data D A) {x : (p : A) → Space (Fin (q.m p))}

theorem image (hv : Knows A v) (hx : Vector D q.axes x) (hc : Knows A c)
    (hz : ∀ p, ZedV (x p)) (hs : ∀ p, Box (c p) (x p)) :
    Says D A (fun p => q.M p (x p) ∈ plane (q.m p) (v p)) := by
  have ht (p) := (q.hl p).std (hz p).std
  exact (partProgram hv (q.evaluate hx hc hz hs) (fun p => (ht p).exponentiate)).congr
    fun p => part_exp (ht p)

theorem expDiff (hr : Knows A r) (hs : Knows A s) (hx : Vector D q.axes x)
    (hc : Knows A c) (hz : ∀ p, ZedV (x p)) (hb : ∀ p, Box (c p) (x p)) :
    Expr D A (fun p => exponential ((linear (q.m p) (r p) - linear (q.m p) (s p))
      (q.M p (x p)))) := by
  have hy := q.evaluate hx hc hz hb
  refine ((monoProgram hr hy).div (monoProgram hs hy)).congr fun p => ?_
  rw [mono_exp,mono_exp,LinearMap.sub_apply,exponential_sub]

end Data

#print axioms part_exp
#print axioms Data.image
#print axioms Data.expDiff
end CubicMin.Machine.Powers
