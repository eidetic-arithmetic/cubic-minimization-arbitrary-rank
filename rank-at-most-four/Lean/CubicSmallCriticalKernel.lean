import CubicMinorVertices
import CubicDeformedBox

namespace CubicSmallCriticalKernel
open CubicPolyhedra CubicDeformedBox CubicMinorVertices
open scoped BigOperators
variable {n : ℕ}

abbrev Row (n : ℕ) := (Fin n × Fin 4) ⊕ Bool

def axis (j : Fin n) (s : ℤ) : Fin n → ℤ := fun i => if i=j then s else 0

def matrix (K : Fin n → Fin n → ℤ) (l : Fin n → ℤ) (j : Fin n) : Row n → Fin n → ℤ
  | .inl (i,a) => match a with
    | 0 => axis i (-1)
    | 1 => axis i 1
    | 2 => K i
    | 3 => -K i
  | .inr false => l
  | .inr true => axis j (-1)
def rhs : Row n → ℤ
  | .inl (_,a) => if a=1 then 1 else 0
  | .inr false => 0
  | .inr true => -1

private theorem axis_value (j : Fin n) (s : ℤ) (x : CubicDeformedBox.V n) :
    CubicMinorVertices.value (axis j s) x=(s:ℝ)*x j := by
  simp [CubicMinorVertices.value,axis,ite_mul]
private theorem neg_value (v : Fin n → ℤ) (x : CubicDeformedBox.V n) :
    CubicMinorVertices.value (-v) x= -CubicMinorVertices.value v x := by
  simp [CubicMinorVertices.value,Finset.sum_neg_distrib]

theorem feasible_iff (K : Fin n → Fin n → ℤ) (l : Fin n → ℤ) (j : Fin n) (x : CubicDeformedBox.V n) :
    x∈CubicMinorVertices.feasible (matrix K l j) rhs ↔
    x∈box n ∧ x j=1 ∧ (∀ i,CubicMinorVertices.value (K i) x=0) ∧ CubicMinorVertices.value l x≤0 := by
  constructor
  · intro h
    have low (i : Fin n) := h (.inl (i,0))
    have high (i : Fin n) := h (.inl (i,1))
    have kp (i : Fin n) := h (.inl (i,2))
    have km (i : Fin n) := h (.inl (i,3))
    have jj := h (.inr true)
    have ll := h (.inr false)
    simp [matrix,rhs,axis_value,neg_value] at low high kp km jj ll
    exact ⟨⟨low,high⟩,le_antisymm (high j) jj,fun i => le_antisymm (kp i) (km i),ll⟩
  · rintro ⟨cube,one,ker,neg⟩ (⟨i,a⟩|b)
    · fin_cases a <;> simp [matrix,rhs,axis_value,neg_value,ker] <;> first | exact cube.1 i | exact cube.2 i
    · cases b <;> simp [matrix,rhs,axis_value,one,neg]

/-- The normalized nonnegative kernel with one additional sign constraint
has a short integral representative, even on a proper coordinate face. -/
theorem small (K : Fin n → Fin n → ℤ) (l : Fin n → ℤ) (j : Fin n) (S : ℕ)
    (size : ∀ i k,|K i k|≤(2:ℤ)^S) (lsize : ∀ i,|l i|≤(2:ℤ)^S)
    (x : CubicDeformedBox.V n) (cube : x∈box n) (one : x j=1)
    (ker : ∀ i,CubicMinorVertices.value (K i) x=0) (sgn : CubicMinorVertices.value l x≤0) :
    ∃ v : Point n,0<v j ∧ (∀ i,0≤v i ∧ v i≤(2:ℤ)^(n.size*n+(4*n+2)*S)) ∧
      (∀ i,∑ k,K i k*v k=0) ∧ ∑ k,l k*v k≤0 := by
  let A := matrix K l j
  let P := CubicMinorVertices.feasible A rhs
  have leOne : 1≤(2:ℤ)^S := one_le_pow₀ (by decide)
  have ax (i k : Fin n) (s : ℤ) (hs : |s|≤1) : |axis i s k|≤(2:ℤ)^S := by
    by_cases eq : k=i <;> simp [axis,eq,hs.trans leOne,pow_nonneg (by decide : (0:ℤ)≤2)] 
  have hb (i : Row n) : |rhs i|≤(2:ℤ)^S := by
    rcases i with ⟨i,a⟩|b
    · fin_cases a <;> simp [rhs,leOne]
    · cases b <;> simp [rhs,leOne]
  have ma (i : Row n) (k : Fin n) : |A i k|≤(2:ℤ)^S := by
    rcases i with ⟨i,a⟩|b
    · fin_cases a <;> simp [A,matrix,size,ax _ _ _ (by decide : |(-1:ℤ)|≤1),ax _ _ _ (by decide : |(1:ℤ)|≤1)]
    · cases b <;> simp [A,matrix,lsize,ax _ _ _ (by decide : |(-1:ℤ)|≤1)]
  have closed : IsClosed P := by
    have cont (i : Row n) : Continuous (CubicMinorVertices.value (A i)) := by unfold CubicMinorVertices.value; fun_prop
    change IsClosed {x : CubicDeformedBox.V n | ∀ i,CubicMinorVertices.value (A i) x≤(rhs i:ℝ)}
    simpa only [Set.setOf_forall] using (isClosed_iInter (fun i => isClosed_le (cont i) (continuous_const (y:=(rhs i:ℝ)))))
  have compact : IsCompact P := isCompact_Icc.of_isClosed_subset closed (fun y hy => ((feasible_iff ..).mp hy).1)
  obtain ⟨a,ha⟩ := compact.extremePoints_nonempty ⟨x,(feasible_iff ..).mpr ⟨cube,one,ker,sgn⟩⟩
  obtain ⟨d,v,pos,_,bound,scale⟩ := small_vertex A rhs (fun _ => S) ma hb a ha
  obtain ⟨ca,aj,ak,al⟩ := (feasible_iff ..).mp ha.1
  have sum (row : Fin n → ℤ) : ((∑ k,row k*v k:ℤ):ℝ)=(d:ℝ)*CubicMinorVertices.value row a := by
    simp [CubicMinorVertices.value,Finset.mul_sum,scale,mul_left_comm]
  have e : height n (∑ _ : Row n,S)=n.size*n+(4*n+2)*S := by simp [height,Row,Nat.mul_comm]
  have pd : (0:ℝ)<d := by exact_mod_cast pos
  refine ⟨v,?_,?_,?_,?_⟩
  · have := scale j; rw [aj,mul_one] at this; exact_mod_cast this.symm ▸ pd
  · intro i
    refine ⟨?_,(le_abs_self _).trans (e ▸ bound i)⟩
    have h : (0:ℝ)≤v i := (scale i).symm ▸ mul_nonneg pd.le (ca.1 i)
    exact_mod_cast h
  · intro i; have h := sum (K i); rw [ak,mul_zero] at h; exact_mod_cast h
  · have h := (sum l).trans_le (mul_nonpos_of_nonneg_of_nonpos pd.le al)
    exact_mod_cast h

end CubicSmallCriticalKernel
