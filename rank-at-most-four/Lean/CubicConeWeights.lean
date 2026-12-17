import CubicRationalActiveRows
import CubicCriticalQuartic

namespace CubicConeWeights
open CubicPolyhedra CubicRationalQuadraticCone CubicPolyhedralSingularCone CubicRationalActiveRows
open Filter
open scoped Topology BigOperators
variable {n k : ℕ}

def col (U : Fin k → Point (n+1)) (i : Fin (n+1)) (j : Fin k) : ℚ := U j i

theorem col_value (U : Fin k → Point (n+1)) (w : Weights k) (i : Fin (n+1)) :
    lin (col U i) w=combine U w i := by simp [lin,col,combine,mul_comm]

theorem NN (U : Fin k → Point (n+1)) (nn : ∀ l i,0≤U l i) (w : Weights k) (pos : ∀ l,0<w l) (i) :
    0≤combine U w i := Finset.sum_nonneg (fun j _ => mul_nonneg (pos j).le (by exact_mod_cast nn j i))

theorem active (U : Fin k → Point (n+1)) (A : Coeff k) (t : Weights k) (g : ∀ l,grad A t l=0) :
    ∃ z : Fin k → ℚ,(∀ l,grad A (fun j => z j) l=0) ∧
      ∀ i,combine U t i=1 → combine U (fun j => z j) i=1 := by
  classical
  let top := fun i => combine U t i=1
  let rows : Fin k ⊕ Fin (n+1) → Fin k → ℚ := Sum.elim (sym A) (fun i => if top i then col U i else 0)
  let rhs : Fin k ⊕ Fin (n+1) → ℚ := Sum.elim (fun _ => 0) (fun i => if top i then 1 else 0)
  have H (i) : lin (rows i) t=(rhs i:ℝ) := by
    cases i with
    | inl l => simpa [rows,rhs,lin,grad] using g l
    | inr l =>
      by_cases e : top l
      · simpa [rows,rhs,e,col_value] using (show combine U t l=1 from e)
      · simp [rows,rhs,e,lin]
  obtain ⟨z,h⟩ := rational rows rhs t H
  refine ⟨z,fun l => by simpa [rows,rhs,grad,lin] using h (.inl l),fun i e => ?_⟩
  simpa [rows,rhs,show top i from e,col_value] using h (.inr i)

theorem path_value (U : Fin k → Point (n+1)) (t z : Weights k) (s : ℝ) :
    combine U (path t z s)=combine U t+s • (combine U z-combine U t) := by
  ext i; simpa only [col_value] using lin_path (col U i) t z s

theorem quad_path (A : Coeff k) (t z : Weights k) (h₁ : ∀ l,grad A t l=0) (h₂ : ∀ l,grad A z l=0) (s : ℝ) :
    bil A (path t z s) (path t z s)=0 := by
  have q (i) : grad A (path t z s) i=0 := by
    change lin (sym A i) _=0
    rw [lin_path,show lin (sym A i) z=0 from h₂ i,show lin (sym A i) t=0 from h₁ i]; ring
  have h := diagonal A (path t z s); simp [q] at h; linarith

end CubicConeWeights
