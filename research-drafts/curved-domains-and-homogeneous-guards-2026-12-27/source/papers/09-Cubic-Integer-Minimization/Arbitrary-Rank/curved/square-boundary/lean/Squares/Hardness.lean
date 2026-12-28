import Squares.Hard

/-! Unconditional noncomputability results for arbitrary hard guards, with
only the natural input varying in one square of two free linear forms. -/
noncomputable section
namespace Squares.One.Guard
open Joint MvPolynomial

theorem hard_undecidable :
    ∃ (d : ℕ) (i : Fin d), 2 ≤ d ∧
    ∀ {I : Type} [Fintype I] (Q : Guard I) (bd : Bool), ¬ Q.Easy bd →
      ∃ P : MvPolynomial (Joint I d) ℤ, P.totalDegree ≤ 3 ∧
        (∀ n : ℕ, (varying P i n).totalDegree ≤ 3) ∧
        (¬ ComputablePred (fun n : ℕ => ∃ z, base z ∈ Q.region bd ∧ eval z (varying P i n) < 0)) ∧
        (¬ ComputablePred (fun n : ℕ => ∀ b : ℤ,
          ∃ z, base z ∈ Q.region bd ∧ eval z (varying P i n) < b)) ∧
        (¬ ComputablePred (fun n : ℕ =>
          ∀ b, (level (Q.region bd) (varying P i n) (Set.Iic b)).Finite)) ∧
        (¬ ComputablePred (fun n : ℕ => SectionOn (Q.region bd) (varying P i n))) ∧
        (¬ ComputablePred (fun n : ℕ => SectionOn (Q.top bd) (varying P i n))) ∧
        (∀ y, ¬ ComputablePred (fun n : ℕ => (level (Q.region bd) (varying P i n) {y}).Finite)) ∧
        (∀ y < 0, ¬ ComputablePred (fun n : ℕ =>
          (level (Q.region bd) (varying P i n) {y}).Nonempty)) := by
  obtain ⟨d,i,hd,h⟩ := hard_family stops_re
  refine ⟨d,i,hd,fun {I} _ Q bd hQ => ?_⟩
  obtain ⟨P,hp,hf⟩ := h Q bd hQ
  refine ⟨P,hp,fun n => (hf n).degree,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun hc => stops_undecidable (hc.of_eq fun n => (hf n).negative)
  · exact fun hc => stops_undecidable (hc.of_eq fun n => (hf n).unbounded)
  · exact fun hc => stops_undecidable (hc.not.of_eq fun n => by rw [(hf n).coercive,not_not])
  · exact fun hc => stops_undecidable (hc.of_eq fun n => (hf n).section_iff)
  · exact fun hc => stops_undecidable (hc.of_eq fun n => (hf n).top_iff)
  · exact fun y hc => stops_undecidable (hc.not.of_eq fun n => by rw [(hf n).fibre y,not_not])
  exact fun y hy hc => stops_undecidable (hc.of_eq fun n => by
    rw [(hf n).image y,or_iff_right hy.not_ge])

end Squares.One.Guard
