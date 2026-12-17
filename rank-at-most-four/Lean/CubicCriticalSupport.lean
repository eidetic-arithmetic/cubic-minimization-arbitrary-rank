import CubicTwoSupportHeight
import CubicRawCriticalLocus

namespace CubicCriticalSupport
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicChartWitness CubicExactCriticalChart CubicCriticalCellDescent
variable {n : ℕ}

theorem third_positive (f : Input (n+1)) (S R : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (r : CubicTwoSupportHeight.width S≤R) (exc : Exceptional f R)
    (x : V (n+1)) (sh : Shell x) (z : value (part 3 f) x=0) (grad : value (inward f) x=0)
    (low : value (part 2 f) x=0) (i j : Fin (n+1)) : ∃ k,k≠i ∧ k≠j ∧ 0<x k := by
  by_contra! no
  obtain ⟨_,_,_,absent,cop,q,_⟩ := exc
  have sparse := CubicTwoSupportHeight.pair f S m cop q x sh z grad low i j
    (fun k hi hj => le_antisymm (no k hi hj) (sh.1.1 k))
  obtain ⟨v,nz,nn,sz,c⟩ := sparse
  exact absent ⟨v,nz,nn,fun k => (sz k).trans (pow_le_pow_right₀ (by decide) r),c⟩

theorem ternary (f : Input 3) (S R : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (r : CubicTwoSupportHeight.width S≤R) (exc : Exceptional f R)
    (x : V 3) (sh : Shell x) (z : value (part 3 f) x=0) (grad : value (inward f) x=0)
    (low : value (part 2 f) x=0) : ∀ i,0<x i := by
  intro i
  obtain ⟨k,k0,k1,pos⟩ := third_positive f S R m r exc x sh z grad low (i.succAbove 0) (i.succAbove 1)
  have e : k=i := by
    revert k0 k1
    refine i.succAboveCases (fun _ _ => rfl) (fun t => ?_) k
    fin_cases t <;> simp
  exact e ▸ pos

theorem twelve (S : ℕ) : CubicTwoSupportHeight.width S≤12*(S+1) := by
  unfold CubicTwoSupportHeight.width CubicBinaryCriticalHeight.rayBits; omega

end CubicCriticalSupport
