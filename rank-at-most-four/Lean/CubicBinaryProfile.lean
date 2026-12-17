import BinaryCubicEncoding
import CubicShiftedJets

namespace CubicBinaryProfile
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality
open CubicShiftedJets IntegerLineOptimizer BinaryCriticalRays

def coeff (f : Input 2) (i j : ℕ) : ℤ := (f.map fun t => if BinaryCubicEncoding.bideg t.2=(i,j) then t.1 else 0).sum
def profile (f : Input 2) : RatCubic := ⟨coeff f 0 3,coeff f 1 2,coeff f 2 1,coeff f 3 0⟩

theorem size (f : Input 2) (i j : ℕ) : |coeff f i j|≤CubicPolarChart.mass f := by
  induction f with
  | nil => simp [coeff,CubicPolarChart.mass]
  | cons t f ih =>
    change |(if _ then t.1 else 0)+coeff f i j|≤|t.1|+CubicPolarChart.mass f
    split <;> first | exact (abs_add_le ..).trans (add_le_add le_rfl ih) | simpa using ih.trans (le_add_of_nonneg_left (abs_nonneg t.1))

theorem form_eq (f : Input 2) (x : V 2) : value (part 3 f) x=form (profile f) (x 0) (x 1) := by
  have cons (t : ℤ × Monomial 2) (l : Input 2) (i j : ℕ) :
      coeff (t::l) i j=(if BinaryCubicEncoding.bideg t.2=(i,j) then t.1 else 0)+coeff l i j := rfl
  induction f with
  | nil => simp [part,value,eval,sparse,form,cubic,profile,coeff]
  | cons t f ih =>
    rcases t with ⟨a,m⟩
    simp only [profile,form,cubic,cons] at ih ⊢
    cases m with
    | constant => simpa [part,deg,BinaryCubicEncoding.bideg,Prod.ext_iff] using ih
    | linear i => fin_cases i <;> simpa [part,deg,BinaryCubicEncoding.bideg,Prod.ext_iff] using ih
    | quadratic i j => fin_cases i <;> fin_cases j <;> simpa [part,deg,BinaryCubicEncoding.bideg,Prod.ext_iff] using ih
    | cubic i j k => fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [part,deg,BinaryCubicEncoding.bideg,cons_value,CubicShiftedJets.mon] at ih ⊢ <;>
        rw [ih] <;> ring

theorem zero_form (p : RatCubic) (z : ¬Nonzero p) (x y : ℝ) : form p x y=0 := by
  unfold Nonzero at z; push_neg at z
  simp [form,cubic,z.1,z.2.1,z.2.2.1,z.2.2.2]

/-- The explicit double-root formula admits a numerator and a nonzero denominator
of size at most ten times the square of a bound for the integral coefficients. -/
theorem fraction (a b c d M : ℤ) (hm : 1≤M)
    (A : |a|≤M) (B : |b|≤M) (C : |c|≤M) (D : |d|≤M)
    (q : ℚ) (root : repeatedSlope ⟨a,b,c,d⟩=some q) :
    ∃ u v : ℤ,v≠0 ∧ q=(u:ℚ)/v ∧ |u|≤10*M^2 ∧ |v|≤10*M^2 := by
  have sq : M≤M^2 := by nlinarith [mul_nonneg (show 0≤M by omega) (show 0≤M-1 by omega)]
  have prod (x y : ℤ) (hx : |x|≤M) (hy : |y|≤M) : |x*y|≤M^2 := by
    rw [abs_mul,pow_two]; exact mul_le_mul hx hy (abs_nonneg _) (by omega)
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · simp [repeatedSlope,hb] at root
    · have bq : (b:ℚ)≠0 := by exact_mod_cast hb
      simp [repeatedSlope,hb,bq] at root
      refine ⟨-c,2*b,by omega,?_,?_,?_⟩
      · push_cast; exact root.symm
      · rw [abs_neg]; omega
      · rw [abs_mul]; norm_num; omega
  · have aq : (a:ℚ)≠0 := by exact_mod_cast ha
    by_cases hg : b^2-3*a*c=0
    · have gq : (b:ℚ)^2-3*a*c=0 := by exact_mod_cast hg
      simp [repeatedSlope,ha,aq,gq] at root
      refine ⟨-b,3*a,by omega,?_,?_,?_⟩
      · push_cast; exact root.symm
      · rw [abs_neg]; omega
      · rw [abs_mul]; norm_num; omega
    · have gq : (b:ℚ)^2-3*a*c≠0 := by exact_mod_cast hg
      simp [repeatedSlope,ha,aq,gq] at root
      refine ⟨9*a*d-b*c,2*(b^2-3*a*c),by omega,?_,?_,?_⟩
      · push_cast; exact root.symm
      · have e := abs_add_le (9*(a*d)) (-(b*c))
        rw [abs_neg,←sub_eq_add_neg] at e
        have p := prod a d A D
        have h := prod b c B C
        rw [abs_mul (9:ℤ)] at e; norm_num at e; rw [mul_assoc]; omega
      · have e := abs_add_le (b*b) (-(3*(a*c)))
        rw [abs_neg,←sub_eq_add_neg] at e
        have p := prod b b B B
        have h := prod a c A C
        rw [abs_mul (3:ℤ)] at e; norm_num at e
        have bb := le_abs_self (b*b)
        rw [pow_two,mul_assoc 3,abs_mul]; norm_num; omega

end CubicBinaryProfile
