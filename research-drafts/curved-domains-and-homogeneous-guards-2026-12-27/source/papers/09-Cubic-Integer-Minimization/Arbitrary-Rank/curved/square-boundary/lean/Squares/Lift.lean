import Squares.Radius

/-!
Lifting positivity on the integer grid to rational vectors and
carrying it through polynomial changes of coordinates.
-/
noncomputable section
namespace Squares.One
open Polynomial Matrix Filter

variable {K I : Type} [Fintype K] [Fintype I]

omit [Fintype K] in
theorem common_denominator (v : I → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : I → ℤ, (fun i => (z i : ℚ)) = times (d : ℚ) v := by
  let d := ∏ i, (v i).den
  have pos : 0 < d := Finset.prod_pos fun i _ => (v i).den_pos
  have one (i : I) : ∃ a : ℤ, (a : ℚ) = (d : ℚ) * v i := by
    obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem (fun i => (v i).den) (Finset.mem_univ i)
    refine ⟨(v i).num * r, ?_⟩
    change d = _ at hr
    rw [hr, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  choose z hz using one
  exact ⟨d,pos,z,funext hz⟩

theorem PositiveTail.psd {G : Matrix I I ℤ[X]} (h : PositiveTail G) :
    ∀ᶠ x in atTop, PSD (atQ G x) := by
  apply h.mono
  intro x hx v
  obtain ⟨d,hd,z,hz⟩ := common_denominator v
  have hz0 : 0 ≤ bil (atQ G x) (fun i => (z i : ℚ)) (fun i => (z i : ℚ)) := by
    unfold bil atQ
    simpa only [Int.cast_sum,Int.cast_mul] using (Int.cast_nonneg (hx z) : (0 : ℚ) ≤ _)
  rw [hz,bil_times] at hz0
  exact nonneg_of_mul_nonneg_right hz0 (by positivity)

theorem PositiveTail.transform {H : Matrix K K ℤ[X]} (h : PositiveTail H)
    (v : I → K → ℤ[X]) : PositiveTail (gram H v) := by
  apply h.mono
  intro x hx z
  let a := fun i => C (z i)
  let y := combination v a
  have e : pair H y y = ∑ i, a i * ∑ j, gram H v i j * a j := by
    unfold y
    rw [pair_left]
    simp only [pair_right,gram,Matrix.of_apply]
  have hy : 0 ≤ eval x (pair H y y) := by
    simp only [pair,eval_finsetSum,eval_mul]
    exact hx (fun i => eval x (y i))
  rw [e] at hy
  simp only [eval_finsetSum,eval_mul,eval_C,a,Finset.mul_sum] at hy
  refine le_trans hy (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype I] in
theorem gram_symmetric {H : Matrix K K ℤ[X]} (h : ∀ i j, H i j = H j i)
    (v : I → K → ℤ[X]) (i j : I) : gram H v i j = gram H v j i := by
  simp only [gram,Matrix.of_apply,pair]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [h l k]
  ring

end Squares.One
