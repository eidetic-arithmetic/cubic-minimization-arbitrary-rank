import Squares.Transference

/-!
A denominator-free Schur complement. The columns implement orthogonal
projection times the pivot. No sign assumption enters the identities.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter
variable {I : Type} [Fintype I] [DecidableEq I]

theorem axes_value (H : Matrix I I ℤ[X]) (i j : I) :
    pair H (axes i) (axes j) = H i j := by simp [pair,axes]

def directions (H : Matrix I I ℤ[X]) (i j : I) (k : I) :=
  H i i * axes j k - H i j * axes i k

def projected (H : Matrix I I ℤ[X]) (i : I) (y : I → ℤ[X]) :=
  H i i • y + (-pair H (axes i) y) • axes i

theorem project_all (H : Matrix I I ℤ[X]) (i : I) (y : I → ℤ[X]) :
    combination (directions H i) y = projected H i y := by
  funext k
  have e : pair H (axes i) y = ∑ j, H i j * y j := by
    simp [pair,axes]
  simp only [combination,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,directions,
    mul_sub,Finset.sum_sub_distrib,projected,Pi.add_apply,e,neg_mul,← sub_eq_add_neg,
    Finset.sum_mul]
  congr 1
  · simp [axes,mul_ite,mul_comm]
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem project_rest (H : Matrix I I ℤ[X]) (i : I) (y : I → ℤ[X]) :
    combination (cut i (directions H i)) (cut i y) = projected H i y := by
  rw [← project_all]
  conv_rhs =>
    unfold combination
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  have e : directions H i i = 0 := funext fun j => sub_self _
  rw [e,smul_zero,zero_add]
  rfl

theorem schur {H : Matrix I I ℤ[X]} (hs : ∀ i j, H i j = H j i)
    (i : I) (y : I → ℤ[X]) :
    (H i i)^2 * pair H y y =
      pair (gram H (cut i (directions H i))) (cut i y) (cut i y) +
        H i i * (pair H (axes i) y)^2 := by
  rw [← gram_value,project_rest,projected,expand hs]
  have e (p q : ℤ[X]) (u v : I → ℤ[X]) :
      pair H (p • u) (q • v) = p*q*pair H u v := by
    rw [pair_scale,pair_comm hs u,pair_scale,pair_comm hs v,mul_assoc]
  rw [e,e,e,axes_value,pair_comm hs y (axes i)]
  ring

end Squares.One
