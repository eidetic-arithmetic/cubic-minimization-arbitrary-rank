import Squares.KernelTest

/-! A finite rank test in the same rational coordinates as the guard. -/

namespace Squares.One.Search
variable {I : Type} [Fintype I] [DecidableEq I] (Q : Guard I)

def Minors := ∀ i j k l, Q.A (unitQ i) (unitQ j)*Q.A (unitQ k) (unitQ l) =
  Q.A (unitQ i) (unitQ l)*Q.A (unitQ k) (unitQ j)

theorem span_read (v : I → ℚ) (j : I) :
    Q.A v (unitQ j) = ∑ i, Q.A (unitQ i) (unitQ j)*v i := by
  rw [Q.sym,linear_read]
  exact Finset.sum_congr rfl fun _ _ => by rw [Q.sym]

theorem low_rank_iff : Module.finrank ℚ Q.A.range ≤ 1 ↔ Minors Q := by
  constructor
  · intro r i j k l
    obtain ⟨b,hb⟩ := finrank_le_one_iff.mp r
    have gen (v : I → ℚ) : ∃ t : ℚ, t • b.val = Q.A v := by
      obtain ⟨t,ht⟩ := hb ⟨Q.A v,v,rfl⟩
      exact ⟨t,congrArg Subtype.val ht⟩
    obtain ⟨a,ha⟩ := gen (unitQ i)
    obtain ⟨b,hb⟩ := gen (unitQ k)
    simp only [← ha,← hb,LinearMap.smul_apply,smul_eq_mul]
    ring
  intro h
  apply finrank_le_one_iff.mpr
  by_cases e : ∀ i j, Q.A (unitQ i) (unitQ j) = 0
  · refine ⟨0,?_⟩
    rintro ⟨_,v,rfl⟩
    refine ⟨0,Subtype.ext ?_⟩
    change (0:ℚ) • (0 : Price (I → ℚ)) = Q.A v
    rw [zero_smul]
    apply prices_equal
    intro j
    simp [span_read Q v,e]
  obtain ⟨i,j,p⟩ := not_forall.mp e |>.imp (fun _ => not_forall.mp)
  refine ⟨⟨_,unitQ i,rfl⟩,?_⟩
  rintro ⟨_,v,rfl⟩
  refine ⟨Q.A v (unitQ j)/Q.A (unitQ i) (unitQ j),Subtype.ext ?_⟩
  change (Q.A v (unitQ j)/Q.A (unitQ i) (unitQ j)) • Q.A (unitQ i) = Q.A v
  apply prices_equal
  intro l
  rw [LinearMap.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff p,
    span_read Q v j,span_read Q v l,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  linarith only [congrArg (fun x => x*v k) (h i j k l)]

def lowRank : Decidable (Module.finrank ℚ Q.A.range ≤ 1) :=
  let _ : Decidable (Minors Q) := by unfold Minors; infer_instance
  decidable_of_iff _ (low_rank_iff Q).symm

end Squares.One.Search
