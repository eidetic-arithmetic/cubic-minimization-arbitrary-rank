import CubicUnitBasis
import CubicRadial

/-! Exact arithmetic queries in the finite real sieve. The input
to the sign problem consists of a finite matrix of positive algebraic
bases and a finite matrix of real algebraic coefficients. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Hyperreal
open scoped Classical
variable {ι β κ : Type} [Fintype β] {f : Marked ι} {c : Cover f β}

def SignQuery (A : β → β → ℝ*) (B : κ → β → ℝ*) : Prop :=
  ∃ z : β → ℤ, ∀ j, 0 < ∑ k, B j k * ∏ i, A k i ^ (z i)

namespace Cover.UnitBasis
variable (a : c.UnitBasis)

def bases (k i : β) : ℝ* := ↑(Real.exp (a.M k i))

theorem pos_base (k i) : 0 < a.bases k i := coe_pos.mpr (Real.exp_pos _)
theorem alg_base (k i) : Alg (a.bases k i) := (a.pairs i).pos.alg k

def multiplier (z : β → ℤ) : Space β := expV (logMap a.M (fun i => ↑(z i)))

theorem multiplier_apply (z : β → ℤ) (k) :
    a.multiplier z k = ∏ i, a.bases k i ^ z i := by
  have he (r : ℝ) (m : ℤ) : Real.exp (r * m) = Real.exp r ^ m := by
    have hp := zpow_pos (Real.exp_pos r) m
    rw [← Real.exp_log hp,Real.log_zpow,Real.log_exp,mul_comm]
  change coeRingHom (Real.exp (logMap a.M (fun i => ↑(z i)) k)) = _
  rw [logMap_apply,Real.exp_sum,map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [he,map_zpow₀];rfl

theorem mul_add (z w : β → ℤ) : a.multiplier (z+w) = a.multiplier z * a.multiplier w := by
  have he : (fun i => (((z+w) i : ℤ) : ℝ)) = (fun i => (z i : ℝ)) + (fun i => (w i : ℝ)) := by
    funext i; simp
  rw [multiplier,he,map_add,expV_add];rfl

theorem unit_col (i : β) :
    logMap a.M (fun j => (((Pi.single i 1 : β → ℤ) j : ℤ) : ℝ)) = fun k => a.M k i := by
  funext k
  simp [logMap_apply,Pi.single_apply]

theorem letter (g) (hg : g ∈ a.gen) : ∃ z, c.Action g (a.multiplier z) := by
  rcases Finset.mem_union.mp hg with h|h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    refine ⟨Pi.single i 1,?_⟩
    rw [multiplier,unit_col]
    exact (a.pairs i).pos.action
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    refine ⟨-Pi.single i 1,?_⟩
    have he : (fun j => (((-(Pi.single i 1 : β → ℤ)) j : ℤ) : ℝ)) =
        -(fun j => (((Pi.single i 1 : β → ℤ) j : ℤ) : ℝ)) := by funext j; simp
    rw [multiplier,he,map_neg,unit_col]
    exact (a.pairs i).neg.action

theorem collect {g : Op ι} (hg : Generated a.gen g) : ∃ z, c.Action g (a.multiplier z) := by
  obtain ⟨m,hm⟩ := hg
  refine words_induction (p := fun g => ∃ z, c.Action g (a.multiplier z)) hm ⟨0,?_⟩ ?_
  · have he : (fun i => (((0 : β → ℤ) i : ℤ) : ℝ)) = 0 := by funext i; simp
    rw [multiplier,he,map_zero,expV_zero]
    exact Action.id
  · intro u hu v hv
    obtain ⟨z,hz⟩ := a.letter _ hu
    obtain ⟨w,hw⟩ := hv
    exact ⟨z+w,a.mul_add z w ▸ hz.comp hw⟩

theorem hit (W : κ → Form ι) (x : Space ι) :
    a.group.Hit W x ↔ SignQuery a.bases (fun j k => W j ((c.d k).A x)) := by
  have he {g z} (h : c.Action g (a.multiplier z)) (j) :
      W j (c.lead (g x)) = ∑ k, W j ((c.d k).A x) * ∏ i, a.bases k i ^ z i := by
    rw [h.lead,weightsAt_apply,map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,mul_comm,multiplier_apply]
  constructor
  · rintro ⟨g,hg,hs⟩
    obtain ⟨z,hz⟩ := a.collect hg
    exact ⟨z,fun j => (hs j).trans_eq (he hz j)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨g,_,hg,_,_,ha⟩ := a.word z
    exact ⟨g,hg,fun j => (hz j).trans_eq (he (z := z) ha j).symm⟩

end Cover.UnitBasis

omit [Fintype β] in
theorem Cover.alg_coeff {W : κ → Form ι} {x : Space ι} (c : Cover f β)
    (hw : ∀ j, AlgL (W j)) (hx : ZedV x) (j k) : Alg (W j ((c.d k).A x)) :=
  hw j ((c.alg k).1 hx.rat.alg)

#print axioms Cover.UnitBasis.hit
end CubicMin
