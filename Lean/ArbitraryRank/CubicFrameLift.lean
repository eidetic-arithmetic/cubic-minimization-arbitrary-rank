import CubicFrameStage

/-! Adjoin an integer point as the first column of a horizontal
frame. Absolute order bounds are raised to integer powers, including
at zero evaluations of the affine forms. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
namespace FrameLift
variable {ι : Type} {x : Space ι} {P : Op ι}

def augment (x : Space ι) (P : Op ι) : Op (Option ι) :=
  (coord none).smulRight (aff x) + hor.comp (P.comp spatial)

theorem eval (x : Space ι) (P : Op ι) (v) :
    augment x P v = v none • aff x + hor (P (spatial v)) := rfl

theorem injective (x : Space ι) (h : Function.Injective P) : Function.Injective (augment x P) := by
  intro v w he
  rw [eval,eval] at he
  have ht : v none = w none := by
    simpa using congrFun he none
  rw [ht,add_right_inj] at he
  have hh : P (spatial v) = P (spatial w) := congrArg spatial he
  rw [← pack_spatial v,← pack_spatial w,ht,h hh]

variable [Fintype ι]

theorem first (x : Space ι) (P : Op ι) : augment x P (unitV none) = aff x := by
  classical
  have he : spatial (unitV (ι := Option ι) none) = 0 := by
    funext i; simp [spatial_apply,unitV]
  rw [eval,he]
  simp [unitV]

theorem next (x : Space ι) (P : Op ι) (j : ι) :
    augment x P (unitV (some j)) = hor (P (unitV j)) := by
  classical
  have he : spatial (unitV (some j)) = unitV j := by
    funext i; simp [spatial_apply,unitV,Pi.single_apply]
  rw [eval,he]
  simp [unitV]

theorem lattice (hx : ZedV x) (h : ZMap P) : ZedV (mat (augment x P)) := by
  rintro ⟨i,_|j⟩
  · rw [mat,first]
    exact hx.aff i
  · rw [mat,next]
    cases i with
    | none => exact Zed.zero
    | some i => exact h (unitV_zed j) i

theorem lower {a b H : ℝ*} {r : ℕ} (hH : 1 ≤ H)
    (h : |b| ^ ((r+1)*2) ≤ H * |a| ^ ((r+1)*2)) :
    b = a * (b/a) ∧ ∀ m ≤ r, (|b/a| ^ m)^2 ≤ H := by
  by_cases he : a = 0
  · rw [he,abs_zero,zero_pow (by omega : (r+1)*2 ≠ 0),mul_zero] at h
    have hb := abs_eq_zero.mp ((pow_eq_zero_iff (by omega : (r+1)*2 ≠ 0)).mp
      (le_antisymm h (pow_nonneg (abs_nonneg _) _)))
    refine ⟨by rw [he,hb,zero_mul],fun m _ => ?_⟩
    rw [← pow_mul,hb,zero_div,abs_zero]
    exact (pow_le_one₀ (le_refl _) zero_le_one).trans hH
  refine ⟨(mul_div_cancel₀ _ he).symm,fun m hm => ?_⟩
  rw [← pow_mul,abs_div]
  rcases le_total (|b| / |a|) 1 with h₁|h₁
  · exact (pow_le_one₀ (div_nonneg (abs_nonneg _) (abs_nonneg _)) h₁).trans hH
  · refine (pow_le_pow_right₀ h₁ (show m*2 ≤ (r+1)*2 by omega)).trans ?_
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos (abs_pos.mpr he) _)).mpr h

theorem lift {r : ℕ} {l : Form (Option ι)} {A : ℕ} (hA : 1 ≤ A)
    (hs : ∀ j, |l (hor (P (unitV j)))| ^ ((r+1)*2) ≤
      A * gauge (aff x) * |l (aff x)| ^ ((r+1)*2)) (j : Option ι) :
    let a := l (aff x)
    let b := l (lin (mat (augment x P)) (unitV j))
    b = a * (b/a) ∧ ∀ m ≤ r, (|b/a| ^ m)^2 ≤ A * gauge (aff x) := by
  have hg : (1:ℝ*) ≤ A * gauge (aff x) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hA) (le_gauge _)
  rw [lin_mat]
  apply lower hg
  cases j with
  | none =>
    rw [first]
    exact le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) _) hg
  | some i => rw [next];exact hs i

end FrameLift
#print axioms FrameLift.lift
end CubicMin
