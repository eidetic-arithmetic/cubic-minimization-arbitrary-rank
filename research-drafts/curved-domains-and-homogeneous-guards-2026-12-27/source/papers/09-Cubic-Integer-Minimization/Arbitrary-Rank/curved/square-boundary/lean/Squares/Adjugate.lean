import Squares.Gram

/-!
Predictable degree bounds the diagonal of the inverse by the reciprocal
diagonal scale. This algebraic proof uses one column of the adjugate.
-/
noncomputable section
namespace Squares.One
open Polynomial Matrix

variable {I : Type} [Fintype I] {G : Matrix I I ℤ[X]}

structure Active (G : Matrix I I ℤ[X]) : Prop where
  rule : Predictable G
  diag : ∀ i, G i i ≠ 0

theorem Active.definite (h : Active G) {a : I → ℤ[X]} (ha : a ⬝ᵥ (G *ᵥ a) = 0) :
    a = 0 := by
  funext i
  have h1 := h.rule a i
  rw [ha,width_zero] at h1
  have h2 := width_eq.mp (Nat.eq_zero_of_le_zero h1)
  simpa [h.diag i] using h2

variable [DecidableEq I]

theorem Active.nonsingular (h : Active G) : G.det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  exact hv (h.definite (by rw [h0,dotProduct_zero]))

theorem adj_column (G : Matrix I I ℤ[X]) (i j : I) :
    (G *ᵥ (fun k => G.adjugate k i)) j = if j = i then G.det else 0 := by
  change (G * G.adjugate) j i = _
  rw [Matrix.mul_adjugate]
  simp [Matrix.one_apply]

theorem adj_value (G : Matrix I I ℤ[X]) (i : I) :
    (fun k => G.adjugate k i) ⬝ᵥ (G *ᵥ (fun k => G.adjugate k i)) =
    G.adjugate i i * G.det := by
  unfold dotProduct
  simp [adj_column]

theorem Active.cofactor_ne (h : Active G) (i : I) : G.adjugate i i ≠ 0 := by
  intro hz
  have h0 := h.definite (a := fun k => G.adjugate k i) (by rw [adj_value,hz,zero_mul])
  have hf := adj_column G i i
  rw [h0,Matrix.mulVec_zero,Pi.zero_apply,ite_eq_left rfl] at hf
  exact h.nonsingular hf.symm

theorem Active.scale (h : Active G) (i : I) :
    (G i i).natDegree + (G.adjugate i i).natDegree ≤ G.det.natDegree := by
  have h1 := h.rule (fun k => G.adjugate k i) i
  have ha := h.cofactor_ne i
  rw [adj_value, width_square ha, ite_eq_right (mt width_eq.mp (h.diag i)),
    width_of_ne (h.diag i), width_of_ne (mul_ne_zero ha h.nonsingular),
    natDegree_mul ha h.nonsingular] at h1
  omega

/-- The numerator for any maximal-degree coordinate has degree at most
the degree of the denominator. Cancellation in the trace is harmless. -/
theorem Active.max_ratio (h : Active G) (i : I)
    (hi : ∀ k, (G k k).natDegree ≤ (G i i).natDegree) :
    ((∑ k, G k k) * G.adjugate i i).natDegree ≤ G.det.natDegree := by
  apply natDegree_mul_le.trans
  apply le_trans _ (h.scale i)
  exact Nat.add_le_add_right (natDegree_sum_le_of_forall_le _ _ (fun k _ => hi k)) _

end Squares.One
