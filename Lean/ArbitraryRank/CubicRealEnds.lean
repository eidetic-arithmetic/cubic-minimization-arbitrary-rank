import Mathlib.Analysis.Polynomial.SignRight
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-! The local and terminal signs used for univariate elimination.
A jump is twice the usual signed contribution to a Cauchy index. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Polynomial SignType Filter Topology
variable {x : ℝ} {p q : ℝ[X]}

def sg (x : ℝ) : ℝ := SignType.cast (sign x)

@[simp] theorem sg_zero : sg 0 = 0 := by rw [sg,sign_zero];rfl
theorem sg_pos (h : 0 < x) : sg x = 1 := by rw [sg,sign_pos h];rfl
theorem sg_neg (h : x < 0) : sg x = -1 := by rw [sg,sign_neg h];rfl
theorem sg_mul (x y : ℝ) : sg (x*y) = sg x * sg y := by
  unfold sg
  rw [sign_mul]
  cases sign x <;> cases sign y <;> norm_num [SignType.cast]

theorem sg_square (h : x ≠ 0) : sg x * sg x = 1 := by
  rcases h.lt_or_gt with h|h
  · simp [sg_neg h]
  · simp [sg_pos h]

def after (p : ℝ[X]) (x : ℝ) : ℝ := SignType.cast (signRight x p)
def before (p : ℝ[X]) (x : ℝ) : ℝ := after (p.comp (-X)) (-x)
def jump (p : ℝ[X]) (x : ℝ) := after p x - before p x

theorem onRight (p : ℝ[X]) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, sg (p.eval y) = after p x :=
  (eventually_sign_eq_signRight x p).mono fun _ h => congrArg SignType.cast h

theorem onLeft (p : ℝ[X]) (x : ℝ) :
    ∀ᶠ y in 𝓝[<] x, sg (p.eval y) = before p x := by
  have h := tendsto_neg_nhdsLT.eventually (onRight (p.comp (-X)) (-x))
  simpa only [before,eval_comp,eval_neg,eval_X,neg_neg] using h

theorem after_eq (h : p.eval x ≠ 0) : after p x = sg (p.eval x) :=
  congrArg SignType.cast (signRight_of_eval_ne_zero h)

theorem before_eq (h : p.eval x ≠ 0) : before p x = sg (p.eval x) := by
  have he : (p.comp (-X)).eval (-x) = p.eval x := by simp
  exact (after_eq (he ▸ h : (p.comp (-X)).eval (-x) ≠ 0)).trans (congrArg sg he)

theorem after_mul (p q : ℝ[X]) (x : ℝ) : after (p*q) x = after p x * after q x := by
  obtain ⟨y,h,hp,hq⟩ := ((onRight (p*q) x).and ((onRight p x).and (onRight q x))).exists
  rw [← h,eval_mul,sg_mul,hp,hq]

theorem before_mul (p q : ℝ[X]) (x : ℝ) : before (p*q) x = before p x * before q x := by
  obtain ⟨y,h,hp,hq⟩ := ((onLeft (p*q) x).and ((onLeft p x).and (onLeft q x))).exists
  rw [← h,eval_mul,sg_mul,hp,hq]

theorem after_factor (x : ℝ) : after (X-C x) x = 1 := by
  obtain ⟨y,h,hy⟩ := ((onRight (X-C x) x).and eventually_mem_nhdsWithin).exists
  rw [← h,eval_sub,eval_X,eval_C]
  exact sg_pos (sub_pos.mpr hy)

theorem before_factor (x : ℝ) : before (X-C x) x = -1 := by
  obtain ⟨y,h,hy⟩ := ((onLeft (X-C x) x).and eventually_mem_nhdsWithin).exists
  rw [← h,eval_sub,eval_X,eval_C]
  exact sg_neg (sub_neg.mpr hy)

theorem jump_nonroot (h : p.eval x ≠ 0) : jump p x = 0 := by
  rw [jump,after_eq h,before_eq h,sub_self]

@[simp] theorem jump_zero (x) : jump 0 x = 0 := by
  obtain ⟨y,h⟩ := (onRight 0 x).exists
  obtain ⟨z,h'⟩ := (onLeft 0 x).exists
  simp [jump,← h,← h']

def posEnd (p : ℝ[X]) : ℝ := sg p.leadingCoeff
def negEnd (p : ℝ[X]) : ℝ := posEnd (p.comp (-X))

theorem onTop (p : ℝ[X]) : ∀ᶠ x in atTop, sg (p.eval x) = posEnd p := by
  by_cases hd : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd]
    simp [posEnd]
  have h := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
  have hp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun e => hd (by rw [e,natDegree_zero]))
  rcases hp.lt_or_gt with ha|ha
  · have hn : 0 ≤ (-p).leadingCoeff := by rw [leadingCoeff_neg];exact neg_nonneg.mpr ha.le
    have ht := tendsto_atTop_of_leadingCoeff_nonneg (by rwa [degree_neg]) hn
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
    rw [eval_neg,neg_pos] at hx
    rw [sg_neg hx,posEnd,sg_neg ha]
  · filter_upwards [(tendsto_atTop_of_leadingCoeff_nonneg h ha.le).eventually
      (eventually_gt_atTop 0)] with x hx
    rw [sg_pos hx,posEnd,sg_pos ha]

theorem onBot (p : ℝ[X]) : ∀ᶠ x in atBot, sg (p.eval x) = negEnd p := by
  have h := tendsto_neg_atBot_atTop.eventually (onTop (p.comp (-X)))
  simpa only [negEnd,eval_comp,eval_neg,eval_X,neg_neg] using h

#print axioms onTop
end CubicMin.RealQE
