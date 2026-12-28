import Squares.Minors

/-!
A terminating decision for the exact fixed-guard criterion. When the
kernel price vanishes, emptiness does not affect the classification.
When there is drift, the modular obstruction and a point are complementary.
-/

namespace Squares.One.Search
variable {I : Type} [Fintype I] [DecidableEq I] (Q : Guard I) (bd : Bool)

def easy : Decidable (Q.Easy bd) :=
  let _ := stationary Q
  if h : Q.Static then .isTrue (.inr (.inl h))
  else
    let _ := lowRank Q
    let _ := driftInhabited Q h bd
    decidable_of_iff (Module.finrank ℚ Q.A.range ≤ 1 ∨ ¬(Q.region bd).Nonempty) (by
      rw [Set.not_nonempty_iff_eq_empty]
      change _ ↔ Q.region bd = ∅ ∨ Q.Static ∨ Module.finrank ℚ Q.A.range ≤ 1
      simp only [h,false_or,or_comm])

def decidableSide : Bool := @decide _ (easy Q bd)

theorem decidableSide_iff :
    decidableSide Q bd = true ↔
      Q.region bd = ∅ ∨ Q.Static ∨ Module.finrank ℚ Q.A.range ≤ 1 :=
  @decide_eq_true_iff _ (easy Q bd)

end Squares.One.Search
