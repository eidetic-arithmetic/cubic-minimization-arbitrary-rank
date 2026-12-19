import CubicPowerSystem

/-! Away from all zero subsums a single quantitative lower bound
suffices to identify the positive leading group. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open scoped Classical
variable {ι : Type} [Fintype ι] {z v : Space ι} {b : ℝ*}

theorem exponential_mono {x y : ℝ*} (h : x ≤ y) : exponential x ≤ exponential y := by
  have he : 1 ≤ exponential (y-x) :=
    (le_add_of_nonneg_left (sub_nonneg.mpr h)).trans (exponential_bound _)
  rwa [exponential_sub,one_le_div (exponential_pos _)] at he

namespace PowerRow
variable (r : PowerRow ι)

def Gap (v z : Space ι) (b : ℝ*) : Prop :=
  ∀ i j, r.l j v < r.l i v → r.l j z ≤ r.l i z - b

def Lower (z : Space ι) (b : ℝ*) : Prop :=
  ∀ s : Finset r.I, ∀ i ∈ s,
    (1 + ∑ j, |r.a j|) * exponential (r.l i z - b) ≤ |∑ j ∈ s, r.term z j|

theorem outside {i} (hi : i ∈ r.highest v) (hg : r.Gap v z b) :
    |∑ j ∈ (r.highest v)ᶜ, r.term z j| <
      (1 + ∑ j, |r.a j|) * exponential (r.l i z - b) := by
  let c := exponential (r.l i z - b)
  have hp : 0 < c := exponential_pos _
  calc
    _ ≤ ∑ j ∈ (r.highest v)ᶜ, |r.term z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ (r.highest v)ᶜ, |r.a j| * c := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hl : r.l j v < r.l i v := by
        refine (r.highest_iff.mp hi j).lt_of_ne fun he => (Finset.mem_compl.mp hj) ?_
        rw [r.highest_iff,he]
        exact r.highest_iff.mp hi
      rw [term,abs_mul,abs_of_pos (exponential_pos _)]
      exact mul_le_mul_of_nonneg_left (exponential_mono (hg _ _ hl)) (abs_nonneg _)
    _ ≤ ∑ j, |r.a j| * c := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => mul_nonneg (abs_nonneg _) hp.le)
    _ < _ := by
      rw [← Finset.sum_mul]
      exact mul_lt_mul_of_pos_right (lt_add_of_pos_left _ zero_lt_one) hp

theorem main (hn : Nonempty r.I) (hg : r.Gap v z b) (hl : r.Lower z b) (hp : 0 < r.eval z) :
    0 < (r.leading v).eval z := by
  obtain ⟨i,hi⟩ := r.top_exists hn v
  have hh := (r.outside hi hg).trans_le (hl _ i hi)
  rw [leading_eval]
  rw [eval,← Finset.sum_add_sum_compl (r.highest v)] at hp
  by_contra! he
  rw [abs_of_nonpos he] at hh
  exact (not_lt_of_ge he) (by linarith only [hp,(abs_lt.mp hh).2])

end PowerRow
namespace PowerSystem
variable {M : Op ι} {d : SignDomain M} {s : PowerSystem ι}

def Gap (s : PowerSystem ι) (v z : Space ι) (b : ℝ*) : Prop :=
  ∀ j, (s.row j).Gap v z b

theorem main (hc : s.Clean d) (hp : s.Pass z) (hr : s.Regular z)
    (hg : s.Gap v z b) (hl : ∀ j, (s.row j).Lower z b) : (s.leading v).Pass z := by
  apply leading_pass.mpr
  intro j
  have hh := hp j
  rw [ite_eq_left (hc.strict hp hr j)] at hh
  exact (s.row j).main (hc.full j) (hg j) (hl j) hh

#print axioms main
end PowerSystem
end CubicMin
