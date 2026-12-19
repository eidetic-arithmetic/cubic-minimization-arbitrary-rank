import CubicLogDirection
import CubicLogMap
import CubicNumbers

/-! Extend a real logarithm matrix to the working real closed field.
Surjectivity only needs to be lifted on coordinate vectors. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {β : Type} [Fintype β] {M : β → β → ℝ}

def realVec (x : β → ℝ) : Space β := fun i => realH (x i)
def realOp (M : β → β → ℝ) : Op β := lin fun p => realH (M p.1 p.2)

theorem realOp_unit (M : β → β → ℝ) (j i) :
    realOp M (unitV j) i = realH (M i j) := lin_unit _ i j

theorem realOp_apply (M : β → β → ℝ) (x : β → ℝ) :
    realOp M (realVec x) = realVec (logMap M x) := by
  funext i
  simp only [realOp,lin_apply,realVec,logMap_apply,map_sum,map_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem realOp_std (M : β → β → ℝ) : StdMap (realOp M) :=
  StdV.lin (fun _ => Std.real _)

theorem realOp_inj (h : Function.Surjective (logMap M)) :
    Function.Injective (realOp M) := by
  classical
  have hu (i : β) : ∃ x, realOp M x = unitV i := by
    obtain ⟨x,hx⟩ := h (fun j => if j = i then 1 else 0)
    refine ⟨realVec x,?_⟩
    rw [realOp_apply,hx]
    funext j
    simp only [realVec,unitV_eq,apply_ite realH,map_one,map_zero]
  choose x hx using hu
  apply LinearMap.injective_iff_surjective.mpr
  intro y
  exact ⟨∑ i, y i • x i,by rw [map_sum];simp only [map_smul,hx,unitV_sum]⟩

#print axioms realOp_inj
end CubicMin.Galois
