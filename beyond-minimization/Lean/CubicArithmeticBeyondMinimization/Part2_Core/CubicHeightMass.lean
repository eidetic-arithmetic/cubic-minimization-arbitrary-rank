import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightEncode

/-! Uniform bounds on the number of walls and on the absolute sums of the expanded coefficients. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard CubicMin.Hard.Trip


namespace Encoding

variable {ι : Type} (j : ℕ)

theorem wall_count (m : ℕ) (e : Sites m → ι) :
    (walls j m e).length = 4 + 9*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [walls,extra,Axes.pos,List.length_append,ih,ge,List.length_cons,List.length_nil]
    omega

theorem old_mass (m : ℕ) (e : Sites m → ι) :
    (old j m e).mass = 3 + 5*dyad j := by
  cases m <;> norm_num [old,top,Axes.offset,Axes.tx,lit,lin,abs_of_pos (dyad_pos j)] <;> ring

theorem wall_mass (m : ℕ) (e : Sites m → ι) :
    small (walls j m e) (100*(dyad j+1)) := by
  have hp := dyad_pos j
  induction m with
  | zero =>
    norm_num [walls,top,Axes.offset,Axes.pos,Axes.tx,lit,lin,abs_of_pos hp]
    omega
  | succ m ih =>
    rw [walls,small_append]
    refine ⟨ih _,?_⟩
    norm_num [extra,top,Axes.offset,Axes.plain,Axes.pos,Axes.tx,Axes.ty,
      lit,lin,abs_of_pos hp,old_mass]
    omega

theorem top_mass (m : ℕ) (e : Sites m → ι) :
    (top j m e).ca.mass ≤ 11*(dyad j+1)^3 := by
  have hp := dyad_pos j
  norm_num [top,Axes.offset,Axes.ca,lit,lin,abs_of_pos hp]
  linarith [sq_nonneg (dyad j)]

theorem plain_mass (e : Fin 3 → ι) : (Axes.plain e).cb.mass = 11 := by
  norm_num [Axes.plain,Axes.cb,lin]

theorem cubic_mass (m : ℕ) (e : Sites m → ι) :
    (cubic j m e).mass ≤ (2*(m:ℤ)+1)*11*(dyad j+1)^3 := by
  induction m with
  | zero =>
    simp only [cubic,Nat.cast_zero,mul_zero,zero_add,one_mul]
    exact top_mass j 0 e
  | succ m ih =>
    have hp : (1:ℤ) ≤ (dyad j+1)^3 := one_le_pow₀ (by linarith [dyad_pos j])
    rw [cubic,Text.mass_add,Text.mass_add,plain_mass,Nat.cast_succ]
    linarith only [ih (fun i => e (.inr (.inr i))),top_mass j (m+1) e,hp]

end Encoding

end CubicMin.Height
