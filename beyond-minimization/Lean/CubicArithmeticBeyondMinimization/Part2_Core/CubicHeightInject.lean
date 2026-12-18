import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightNear

/-! Arithmetic exclusion of grid collisions. No primitivity or reduction of the two exponents is required. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


theorem different (R : Roots) {p q u v : ℕ} (h : (p,q) ≠ (u,v)) :
    R.r^p*R.s^q-R.r^u*R.s^v ≠ 0 := by
  rw [← R.exp_power,← R.exp_power]
  intro he
  have hx := exp_injective (sub_eq_zero.mp he)
  by_cases e : p = u
  · subst u
    have hf : (q:ℝ)*R.b = v*R.b := by linarith
    have eq : q = v := by exact_mod_cast mul_right_cancel₀ R.b_pos.ne' hf
    subst v
    exact h rfl
  · exact roots_independent R p v u q e (by linarith)

theorem read_sub (R : Roots) (x y : Nine → ℤ) :
    read R (fun i => x i - y i) = read R x - read R y := by
  simp only [read,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

namespace Scale

variable {R : Roots} {m n D K L : ℕ} {X W U Z : ℝ}
variable (S : Scale R m n D K L X W U Z)
include S

theorem independent {p q u v : ℕ} (hp : p ≤ D) (hq : q ≤ D) (hu : u ≤ D)
    (hv : v ≤ D) (h : (p,q) ≠ (u,v)) : node m n p q ≠ node m n u v := by
  intro he
  have hx : exp (-(100*U)) ≤ |R.r^p*R.s^q-R.r^u*R.s^v| := by
    have hz := different R h
    rw [← read_tensor,← read_tensor,← read_sub] at hz ⊢
    refine read_small S.large (fun i => ?_) hz
    rw [Int.cast_sub]
    have h1 : 2*exp (2*(D:ℝ)) ≤ exp U := by
      have h2 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
      refine (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      linarith [S.ample]
    exact (abs_sub _ _).trans (by linarith [tensor_exp hp hq i,tensor_exp hu hv i])
  have h1 := S.close_power hp hq (show 1 ≤ L from S.hL)
  have h2 := S.close_power hu hv (show 1 ≤ L from S.hL)
  simp only [Nat.mul_one,he] at h1 h2
  have h3 : exp (-Z-U) ≤ exp (-(200*U)) :=
    exp_le_exp.mpr (by linarith [S.error,S.large])
  have ht : |R.r^p*R.s^q-R.r^u*R.s^v| ≤ 2*exp (-Z-U) := by
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  linarith [S.tight,exp_pos (-(200*U))]

theorem inject : Function.Injective
    (fun i : Cell D D => node m n i.1.val i.2.val) := by
  rintro ⟨p,q⟩ ⟨u,v⟩ he
  by_contra h
  apply S.independent p.isLt.le q.isLt.le u.isLt.le v.isLt.le _ he
  intro hh
  apply h
  exact Prod.ext (Fin.ext (congrArg Prod.fst hh)) (Fin.ext (congrArg Prod.snd hh))

end Scale

end CubicMin.Height
