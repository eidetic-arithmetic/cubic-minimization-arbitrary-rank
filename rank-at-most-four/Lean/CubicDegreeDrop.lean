import CubicQuadraticThreshold

namespace CubicDegreeDrop
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicQuadraticThreshold CubicQuadraticLift
variable {n : ℕ}

def truncated (f : Input n) := f.filter fun t => deg t.2≤2

theorem isQuadratic (f : Input n) : IsQuadratic (truncated f) := by
  intro t ht; exact of_decide_eq_true (List.mem_filter.mp ht).2

theorem mass (f : Input n) : CubicPolarChart.mass (truncated f)≤CubicPolarChart.mass f := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    by_cases h : deg t.2≤2 <;> simp [truncated,CubicPolarChart.mass,List.filter_cons,h] at * <;> linarith [abs_nonneg t.1]

theorem value_eq (f : Input n) (x : V n) : value (truncated f) x+value (part 3 f) x=value f x := by
  induction f with
  | nil => simp [truncated,part,value,sparse,eval]
  | cons t f ih =>
    rcases t with ⟨a,m⟩; cases m <;>
      simp [truncated,part,deg,List.filter_cons,cons_value] at * <;> linarith only [ih]

theorem small_point (f : Input n) (r : n≤4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (zero : ∀ x,value (part 3 f) x=0) (x : Point n) (h : Hit f x) :
    ∃ z,Hit f z ∧ boundedPoint (witnessWidth n S) z := by
  have eq (y) : value (truncated f) y=value f y := by simpa only [zero,add_zero] using value_eq f y
  have ht : Hit (truncated f) x := ⟨h.1,(eq _).trans_le h.2⟩
  obtain ⟨z,ok,b⟩ := CubicQuadraticThreshold.small_point n r _ (isQuadratic f) S ((mass f).trans m) x ht
  exact ⟨z,⟨ok.1,(eq _).symm.trans_le ok.2⟩,b⟩

end CubicDegreeDrop
