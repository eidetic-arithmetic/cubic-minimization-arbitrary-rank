import CubicLexRationalHeight
namespace CubicLexExtrema
open CubicDeformedBox CubicPenaltyLimit Set Filter
open scoped Topology
variable {n : ℕ}

def Best (K : Set (V n)) (a : V n) := ∀ (i : Fin n) (y : V n), y∈K →
  (∀ j : Fin n,j.val < i.val → y j=a j) → a i≤y i

theorem exists_best (K : Set (V n)) (compact : IsCompact K) (ne : K.Nonempty) :
    ∃ a∈K,Best K a := by
  have flag (k : ℕ) (hk : k≤n) : ∃ a∈K,∀ (i : Fin n),i.val < k →
      ∀ y∈K,(∀ j : Fin n,j.val < i.val → y j=a j) → a i≤y i := by
    induction k with
    | zero => obtain ⟨a,h⟩ := ne; exact ⟨a,h,by simp⟩
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      obtain ⟨a,ha,H⟩ := ih (by omega)
      let F := ⋂ (j : Fin n) (_ : j.val < k),{y : V n | y j=a j}
      have cl : IsClosed F := isClosed_iInter (fun j => isClosed_iInter (fun _ => isClosed_eq (continuous_apply j) continuous_const))
      have ma : a∈F := by simp [F]
      obtain ⟨b,hb,minimum⟩ := (compact.inter_right cl).exists_isMinOn ⟨a,ha,ma⟩ (continuous_apply i).continuousOn
      have eq (j : Fin n) (h : j.val < k) : b j=a j := mem_iInter₂.mp hb.2 j h
      refine ⟨b,hb.1,fun j hj y hy h => ?_⟩
      by_cases e : j.val=k
      · have same : j=i := Fin.ext e
        apply same ▸ minimum
        exact ⟨hy,mem_iInter₂.mpr (fun l hl => (h l (by omega)).trans (eq l hl))⟩
      · have prev : j.val < k := by omega
        rw [eq j prev]; exact H j prev y hy fun l hl => (h l hl).trans (eq l (by omega))
  obtain ⟨a,ha,h⟩ := flag n le_rfl
  exact ⟨a,ha,fun i => h i i.isLt⟩

/-- A two-sided affine variation through a lexicographic minimum has zero velocity. -/
theorem line_rigid (K : Set (V n)) (a v : V n) (best : Best K a)
    (near : ∀ᶠ t : ℝ in 𝓝 0,a+t • v∈K) : v=0 := by
  have hz (k : ℕ) : ∀ j : Fin n,j.val < k → v j=0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro j hj; by_cases p : j.val < k
      · exact ih j p
      have loc : IsLocalMin (fun t : ℝ => a j+t*v j) 0 := by
        filter_upwards [near] with t h
        simpa using best j _ h (fun l hl => by simp [ih l (by omega)])
      have slope : HasDerivAt (fun t : ℝ => a j+t*v j) (v j) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v j)).const_add (a j)
      exact loc.hasDerivAt_eq_zero slope
  exact funext fun i => hz n i i.isLt
end CubicLexExtrema
