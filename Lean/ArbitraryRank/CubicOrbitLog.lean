import CubicLogMap
import CubicPeakedUnit
import CubicOrbitUnit

/-! A single unit suffices for all slots of a template. Its different
orbit products have an invertible logarithm matrix. The proof does
not require choosing a basis of the unit group of a relative field. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois.Layout
open scoped Classical
variable {D : IntermediateField ℚ K} {ι β : Type} {L : Layout ι β} {n : ℤ} {u : D}
  [Fintype β]

def row (L : Layout ι β) (g : G) (x : β → ℝ) (k : β) : ℝ :=
  ∑ i, (L.wt g i k 0 : ℝ) * x i

theorem row_eq {g : G} {i k : β} (h : twist g (L.part i) = L.part k) (x) :
    L.row g x k = (if twist g (L.slot i 0) = L.slot k 0 then (2:ℝ) else -1) * x i := by
  rw [row,Finset.sum_eq_single i]
  · simp [wt,h]
  · intro j _ hji
    have hh : twist g (L.part j) ≠ L.part k :=
      fun hj => hji (L.distinct (twist_inj g (hj.trans h.symm)))
    simp [wt,hh]
  · simp

theorem row_le (L : Layout ι β) (x : β → ℝ) (k) (hk : 0 < x k)
    (hm : ∀ i, |x i| ≤ x k) (g : G) : L.row g x k ≤ 2*x k := by
  obtain ⟨p,hp⟩ := L.perm g
  have h := (hp (p.symm k)).1
  rw [Equiv.apply_symm_apply] at h
  rw [row_eq h]
  have he := abs_le.mp (hm (p.symm k))
  split <;> linarith

variable [NumberField D]

def logs (L : Layout ι β) (u : D) (k i : β) : ℝ := lg (L.orbitUnit u i k 0)

omit [Fintype β] in
theorem logs_eq (L : Layout ι β) (hu : u ≠ 0) (k i) :
    L.logs u k i = ∑ σ : Emb D, lg (σ u) * (L.wt (liftEmb σ) i k 0 : ℝ) := by
  rw [logs,lg,orbitUnit,map_prod,norm_prod,Real.log_prod]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_zpow₀,norm_zpow,Real.log_zpow,mul_comm]
    rfl
  · exact fun σ _ => norm_ne_zero_iff.mpr ((map_ne_zero _).mpr
      (zpow_ne_zero _ ((map_ne_zero σ).mpr hu)))

theorem logs_row (L : Layout ι β) (hu : Peak D.val n u) (x : β → ℝ) (k) :
    logMap (L.logs u) x k =
      ∑ σ : Emb D, lg (σ u) * (L.row (liftEmb σ) x k - 2*x k) := by
  simp only [logMap_apply,L.logs_eq hu.ne,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,hu.sum,zero_mul,sub_zero,Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => by simp only [row,Finset.mul_sum,mul_assoc]

namespace Over
variable [Fintype ι] (h : L.Over D)
include h

omit [NumberField D] in
theorem row_id (x : β → ℝ) (k) : L.row (liftEmb D.val) x k = 2*x k := by
  have hp := h.restrict_part 1 k
  have hs := h.restrict_slot 1 k 0
  rw [twist_one] at hp hs
  rw [show post 1 D.val = D.val by rfl] at hp hs
  rw [row_eq hp,ite_eq_left hs]

omit [NumberField D] in
theorem row_cc (x : β → ℝ) (k) : L.row (liftEmb (post cc D.val)) x k = 2*x k := by
  rw [row_eq ((h.restrict_part cc k).trans (L.fixed k)),h.restrict_slot,
    ite_eq_left ((L.real k 0).mpr rfl)]

omit [NumberField D] in
theorem row_drop (x : β → ℝ) (k) (hk : 0 < x k) :
    ∃ σ : Emb D, L.row (liftEmb σ) x k < 2*x k := by
  obtain ⟨g,hg,he⟩ := L.transit k 1
  refine ⟨post g D.val,?_⟩
  rw [row_eq ((h.restrict_part g k).trans hg),h.restrict_slot,he,
    ite_eq_right ((L.separate k).ne (by decide : (1:Fin 3) ≠ 0))]
  linarith

theorem onto (hu : Peak D.val n u) : Function.Surjective (logMap (L.logs u)) := by
  apply logMap_onto
  intro x k hk hm
  rw [L.logs_row hu]
  have strict (σ : Emb D) (he : L.row (liftEmb σ) x k < 2*x k) :
      0 < lg (σ u) * (L.row (liftEmb σ) x k - 2*x k) := by
    have h1 : σ ≠ D.val := fun hh => he.ne (hh.symm ▸ h.row_id x k)
    have h2 : σ ≠ post cc D.val := fun hh => he.ne (hh.symm ▸ h.row_cc x k)
    exact mul_pos_of_neg_of_neg (hu.neg σ h1 h2) (sub_neg.mpr he)
  refine Finset.sum_pos' (fun σ _ => ?_) ?_
  · rcases (L.row_le x k hk hm (liftEmb σ)).eq_or_lt with hh|hh
    · rw [hh,sub_self,mul_zero]
    · exact (strict σ hh).le
  · obtain ⟨σ,hσ⟩ := h.row_drop x k hk
    exact ⟨σ,Finset.mem_univ _,strict σ hσ⟩

end Over
#print axioms Over.onto
end CubicMin.Galois.Layout
