import CubicRankFourBinaryVerifier
import CubicThresholdBudgetPolynomial

namespace CubicRankFourThreshold
open CubicPolyhedra RationalProjection OneRecessionDirection CubicRawWitnessBudget CubicRankFourBinaryVerifier
open CubicBinaryThresholdBudget CubicThresholdReduction CubicSmallFeasibleCells TernarySlices
variable {n p : ℕ}

theorem rankFour_threshold_in_NP :
    ∃ sizeBound gateBound : Polynomial ℕ,
      ∀ {n : ℕ} (P : List (Inequality n)) (f : Objective n) (t : ℚ),rank P≤4 →
      let L := inputBits P f t
      ((∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t) ↔
        ∃ z : Certificate P L,(verify P f t z).1=true) ∧
      ∀ z : Certificate P L,size P L z≤sizeBound.eval L ∧ (verify P f t z).2≤gateBound.eval L := by
  obtain ⟨⟨s,hs⟩,⟨g,hg⟩⟩ := CubicBinaryThresholdBudget.polynomial
  refine ⟨s,g,?_⟩; intro n P f t r
  refine ⟨CubicRankFourBinaryVerifier.complete P f t r,?_⟩
  intro z; rw [hs,hg]; exact ⟨(measured P f t r z).2.2,(measured P f t r z).2.1⟩

private theorem sum_bound {α : Type*} (xs : List α) (f : α → ℕ) (K : ℕ) (h : ∀ x∈xs,f x≤K) :
    (xs.map f).sum≤xs.length*K := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem encoding_bound (r : ℕ) (cs : List (Clause p)) :
    inputBits (domain p r) (objective r cs) 0≤
      (2*p+r)*(1+4*(p+r+1))+5*(8*cs.length+r)+2 := by
  let P := domain p r
  let f := objective r cs
  have little (v : ℚ) (ok : CubicRawBitInput.fits 2 v) : ratBits v≤4 :=
    Nat.add_le_add (Nat.size_le.mpr ok.1) (Nat.size_le.mpr ok.2)
  have rr (h : Inequality (p+r)) (mem : h∈P) (i : Fin (p+r+1)) : ratBits (packed h i)≤4 := by
    change h∈orthant (p+r)++_ at mem
    rcases List.mem_append.mp mem with neg|pos
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp neg
      refine Fin.cases (by simp [packed,ratBits]) (fun j => ?_) i
      change ratBits (-(axis k j))≤4; by_cases e : j=k <;> simp [axis,e,ratBits]
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp pos
      refine Fin.cases (by simp [packed,ratBits]) (fun j => ?_) i
      change ratBits (axis (k.castAdd r) j)≤4; by_cases e : j=k.castAdd r <;> simp [axis,e,ratBits]
  have row : rowBudget P≤P.length*(4*(p+r+1)) := by
    apply sum_bound; intro h mem
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => rr h mem i)).trans_eq (by simp; ring)
  have coeff := sum_bound f (fun x => ratBits x.1) 4 (fun x hx => little _ ((CubicExactRankThreshold.fields r cs).2 x hx))
  have length := sparse_size r cs
  have count : P.length=2*p+r := domain_rows p r
  change P.length+f.length+rowBudget P+_+ratBits 0+1≤_
  have terms : f.length≤8*cs.length+r := length
  rw [count] at row ⊢; rw [show ratBits 0=1 by simp [ratBits]]; nlinarith only [row,coeff,terms]

theorem rankFour_threshold_NP_complete (cs : List (Clause p)) :
    let P := domain p 4
    let f := objective 4 cs
    rank P=4 ∧ P.length=2*p+4 ∧ f.length≤8*cs.length+4 ∧
      inputBits P f 0≤(2*p+4)*(1+4*(p+5))+5*(8*cs.length+4)+2 ∧
      ((∃ a : Fin p → Bool,∀ c∈cs,trueClause a c=true) ↔
        ∃ z : Certificate P (inputBits P f 0),(verify P f 0 z).1=true) := by
  let P := domain p 4
  have eq : rank P=4 := rank_exact p 4
  exact ⟨eq,domain_rows p 4,sparse_size 4 cs,encoding_bound 4 cs,(threshold_zero 4 cs).symm.trans
    (CubicRankFourBinaryVerifier.complete P _ 0 eq.le)⟩
end CubicRankFourThreshold
