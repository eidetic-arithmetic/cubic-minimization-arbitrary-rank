import Squares.Vectors

/-!
Integer cost after a single clearing of denominators. The rational centre
gives existence of a least value. Each candidate has a polynomial value
with a positive constant denominator.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

variable {I : Type} [Fintype I]

def cost (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d x : ℤ) (z : I → ℤ) :=
  d * (∑ i, ∑ j, eval x (G i j) * z i * z j) + 2 * ∑ i, eval x (b i) * z i

theorem cost_cast (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) {d : ℤ} (hd : 0 < d)
    (x : ℤ) (z : I → ℤ) :
    (cost G b d x z : ℚ) =
      d * quad (atQ G x) (price b d x) 0 (fun i => (z i : ℚ)) := by
  have nd : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [cost,quad,atQ,price,lin,bil,Int.cast_add,Int.cast_mul,Int.cast_sum,
    Int.cast_ofNat,add_zero,mul_add,mul_left_comm (d : ℚ) 2]
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

theorem optimal_iff (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) {d : ℤ} (hd : 0 < d)
    (x : ℤ) (z : I → ℤ) :
    Optimal G b d x z ↔ ∀ w, cost G b d x z ≤ cost G b d x w := by
  unfold Optimal
  apply forall_congr'
  intro w
  have hp : (0 : ℚ) < d := by exact_mod_cast hd
  rw [← Int.cast_le (R := ℚ), cost_cast G b hd, cost_cast G b hd,mul_le_mul_iff_right₀ hp]

theorem least_cost {G : Matrix I I ℤ[X]} (b : I → ℤ[X]) {d x : ℤ} (hd : 0 < d)
    (ht : ∃ t : ℚ, ∀ z, t ≤ (cost G b d x z : ℚ)) :
    ∃ z, Optimal G b d x z := by
  obtain ⟨t,ht⟩ := ht
  have bound : ∃ m, ∀ a, a ∈ range (cost G b d x) → m ≤ a := by
    refine ⟨⌊t⌋,?_⟩
    rintro _ ⟨z,rfl⟩
    exact Int.cast_le.mp ((Int.floor_le t).trans (ht z))
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := Int.exists_least_of_bdd bound ⟨_,0,rfl⟩
  exact ⟨z,(optimal_iff G b hd x z).mpr fun w => hz _ ⟨w,rfl⟩⟩

theorem Active.attains {G : Matrix I I ℤ[X]} (h : Active G)
    (hs : ∀ i j, G i j = G j i) (hp : PositiveTail G)
    (b : I → ℤ[X]) {d : ℤ} (hd : 0 < d) :
    ∀ᶠ x in atTop, ∃ z, Optimal G b d x z := by
  classical
  filter_upwards [hp.psd,eventually_ne h.nonsingular] with x hps hn
  let c := centre G b d x
  refine least_cost b hd ⟨d * -bil (atQ G x) c c,fun z => ?_⟩
  rw [cost_cast G b hd]
  apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg hd.le)
  have p := hps (fun i => (z i : ℚ) - c i)
  rw [cost_identity G b d x hn hs (fun i => (z i : ℚ))] at p
  exact neg_le_iff_add_nonneg.mpr p

namespace Formula
def score (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d : ℤ) (F : Formula I) :=
  C d * pair G F.num F.num + C (2*F.d) * ∑ i, b i * F.num i

theorem Fits.score {F : Formula I} {x : ℤ} {z : I → ℤ}
    (h : F.Fits x z) (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d : ℤ) :
    eval x (Formula.score G b d F) = F.d^2 * cost G b d x z := by
  unfold Fits at h
  simp only [Formula.score,pair,cost,eval_add,eval_mul,eval_C,eval_finsetSum,← h,
    mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

end Formula
end Squares.One
