import CubicQuadraticLift
import CubicSmallCriticalKernel

namespace CubicQuadraticPolar
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets CubicQuadraticLift
open scoped BigOperators
variable {n : ℕ}

def unit (i : Fin n) : Fin n → ℤ := fun k => if k=i then 1 else 0
def rowTerm (i : Fin n) : Monomial n → Fin n → ℤ
  | .quadratic j k => fun a => unit i j*unit k a+unit i k*unit j a
  | _ => 0
def linTerm : Monomial n → Fin n → ℤ | .linear i => unit i | _ => 0
def row (f : Input n) (i k : Fin n) := (f.map (fun t => t.1*rowTerm i t.2 k)).sum
def lin (f : Input n) (i : Fin n) := (f.map (fun t => t.1*linTerm t.2 i)).sum

private theorem unit_dot (i : Fin n) (x : V n) : CubicMinorVertices.value (unit i) x=x i := by simp [CubicMinorVertices.value,unit,ite_mul]

private theorem dot_add (a b : Fin n → ℤ) (x : V n) :
    CubicMinorVertices.value (fun i => a i+b i) x=CubicMinorVertices.value a x+CubicMinorVertices.value b x := by
  simp [CubicMinorVertices.value,add_mul,Finset.sum_add_distrib]
private theorem dot_scale (a : Fin n → ℤ) (c : ℤ) (x : V n) :
    CubicMinorVertices.value (fun i => c*a i) x=(c:ℝ)*CubicMinorVertices.value a x := by
  simp [CubicMinorVertices.value,mul_assoc,Finset.mul_sum]
private theorem dot_zero (x : V n) : CubicMinorVertices.value (0 : Fin n → ℤ) x=0 := by simp [CubicMinorVertices.value]

theorem linear (f : Input n) (x : V n) : value (part 1 f) x=CubicMinorVertices.value (lin f) x := by
  induction f with
  | nil => exact (dot_zero x).symm
  | cons t f ih =>
    have eq : lin (t::f)=fun i => t.1*linTerm t.2 i+lin f i := rfl
    rw [eq,dot_add,dot_scale,←ih]; rcases t with ⟨a,m⟩; cases m <;> simp [part,deg,List.filter_cons,linTerm,cons_value,CubicShiftedJets.mon,unit_dot,dot_zero]

theorem row_size (f : Input n) (i k : Fin n) : |row f i k|≤2*CubicPolarChart.mass f := by
  have ub (j k : Fin n) : |unit j k|≤(1:ℤ) := by simp [unit]; split <;> decide
  have tr (m : Monomial n) : |rowTerm i m k|≤2 := by
    cases m with
    | quadratic j l =>
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul]
      have z (a b c d : Fin n) : |unit a b| * |unit c d|≤1 := by simpa using mul_le_mul (ub a b) (ub c d) (abs_nonneg _) zero_le_one
      linarith [z i j l k,z i l j k]
    | _ => norm_num [rowTerm]
  induction f with
  | nil => simp [row,CubicPolarChart.mass]
  | cons t f ih =>
    change |t.1*rowTerm i t.2 k+row f i k|≤2*(|t.1|+CubicPolarChart.mass f)
    apply (abs_add_le ..).trans; rw [abs_mul]
    linarith only [ih,mul_le_mul_of_nonneg_left (tr t.2) (abs_nonneg t.1)]

theorem lin_size (f : Input n) (i : Fin n) : |lin f i|≤CubicPolarChart.mass f := by
  have b (m : Monomial n) : |linTerm m i|≤1 := by
    cases m <;> simp [linTerm,unit] <;> split <;> decide
  induction f with
  | nil => simp [lin,CubicPolarChart.mass]
  | cons t f ih =>
    change |t.1*linTerm t.2 i+lin f i|≤|t.1|+_
    apply (abs_add_le ..).trans; rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (b _)) ih

theorem row_cons (t : ℤ × Monomial n) (f : Input n) (v : V n) (i : Fin n) :
    CubicMinorVertices.value (row (t::f) i) v=(t.1:ℝ)*CubicMinorVertices.value (rowTerm i t.2) v+CubicMinorVertices.value (row f i) v := by
  change CubicMinorVertices.value (fun k => t.1*rowTerm i t.2 k+row f i k) v=_
  rw [dot_add,dot_scale]

theorem row_quadratic (u : V n) (i j k : Fin n) :
    CubicMinorVertices.value (rowTerm i (.quadratic j k)) u=(unit i j:ℝ)*u k+(unit i k:ℝ)*u j := by
  rw [rowTerm,dot_add,dot_scale,dot_scale,unit_dot,unit_dot]

theorem coordinate_deriv (f : Input n) (v : V n) (i : Fin n) : HasDerivAt
    (fun t : ℝ => value (part 2 f) (fun k => v k+t*(unit i k:ℝ))) (CubicMinorVertices.value (row f i) v) 0 := by
  induction f with
  | nil => simpa [part,row,CubicMinorVertices.value,value,eval,sparse] using hasDerivAt_const (0:ℝ) (0:ℝ)
  | cons t f ih =>
    rcases t with ⟨a,m⟩; rw [row_cons]
    cases m with
    | quadratic j k =>
      have h (k : Fin n) : HasDerivAt (fun t : ℝ => v k+t*(unit i k:ℝ)) (unit i k:ℝ) 0 := by
        simpa using (hasDerivAt_const (0:ℝ) (v k)).add ((hasDerivAt_id 0).mul_const (unit i k:ℝ))
      have der := ((h j).mul (h k)).const_mul (a:ℝ)
      simp only [zero_mul,add_zero] at der
      simp only [row_quadratic,part,List.filter_cons,deg,decide_true,if_true,cons_value,CubicShiftedJets.mon]
      convert der.add ih using 1 <;> first | rfl | ring
    | _ => simpa [part,deg,rowTerm,dot_zero] using ih

theorem row_nonnegative (f : Input n) (v : V n) (nn : ∀ k,0≤v k) (cop : ∀ x : V n,(∀ k,0≤x k) → 0≤value (part 2 f) x)
    (zero : value (part 2 f) v=0) (i : Fin n) : 0≤CubicMinorVertices.value (row f i) v := by
  apply ge_of_tendsto (coordinate_deriv f v i).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have tp : 0<t := ht
  have pos := cop (fun k => v k+t*(unit i k:ℝ)) (fun k => add_nonneg (nn k) (mul_nonneg tp.le (by simp [unit]; split <;> norm_num)))
  simpa [zero,smul_eq_mul] using mul_nonneg (inv_nonneg.mpr tp.le) pos

end CubicQuadraticPolar
