import Squares.OddSquares
import Squares.SectionDegree

/-! A polynomial identity representing Y modulo any positive odd integer.
Three affine squares suffice, leaving the fourth pad at zero. -/
noncomputable section
namespace Squares.Pads
open Polynomial

def AffinePads (r : Fin 4 → ℤ[X]) := ∀ i, (r i).natDegree ≤ 1

theorem pad_lift {s : ℤ} (hs : 0 < s) (ho : Odd s) :
    ∃ (r : Fin 4 → ℤ[X]) (q : ℤ[X]), AffinePads r ∧ q.natDegree ≤ 2 ∧
      padCost r = X + (s : ℤ[X])*q := by
  obtain ⟨a,b,k,hk⟩ := odd_mod hs ho
  obtain ⟨v,hv⟩ := ho
  let u := v+1
  have he : 4*u^2 = 1+s*(s+2) := by dsimp [u]; rw [hv]; ring
  let r : Fin 4 → ℤ[X] := ![C u*(X+1),C (a*u)*(X-1),C (b*u)*(X-1),0]
  let q : ℤ[X] := C (s+2)*X+C (k*u^2)*(X-1)^2
  have deg (c : ℤ) {p : ℤ[X]} (hp : p.natDegree ≤ 1) :
      (C c*p).natDegree ≤ 1 := natDegree_mul_le.trans (by rwa [natDegree_C,zero_add])
  refine ⟨r,q,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact deg _ ((natDegree_add_le _ _).trans (by simp))
    · exact deg _ ((natDegree_sub_le _ _).trans (by simp))
    · exact deg _ ((natDegree_sub_le _ _).trans (by simp))
    simp [r]
  · apply (natDegree_add_le _ _).trans
    refine max_le ((deg _ natDegree_X.le).trans (by decide)) (natDegree_mul_le.trans ?_)
    rw [natDegree_C,zero_add,natDegree_pow]
    have ht : (X-1 : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    omega
  have hp := congrArg (C : ℤ →+* ℤ[X]) hk
  have hh := congrArg (C : ℤ →+* ℤ[X]) he
  simp only [map_add,map_pow,map_mul,map_one,map_ofNat] at hp hh
  have cast : (s : ℤ[X]) = C s := by simp
  rw [cast]
  simp only [r,q,padCost,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,map_mul,map_add,map_pow,map_ofNat]
  linear_combination (C u)^2*(X-1)^2*hp + X*hh

end Squares.Pads
