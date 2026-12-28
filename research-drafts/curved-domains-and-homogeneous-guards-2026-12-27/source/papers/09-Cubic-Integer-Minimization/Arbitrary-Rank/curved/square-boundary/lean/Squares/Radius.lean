import Squares.Ratios
import Squares.HeightIdentity
import Mathlib.Algebra.QuadraticDiscriminant

/-!
The coordinate bound at the heart of conditional enumeration.
All costs and centres in the application are rational.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Matrix

variable {I : Type} [Fintype I] {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def PSD (H : I → I → R) := ∀ y, 0 ≤ bil H y y

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem bil_comm {H : I → I → R} (hs : ∀ i j, H i j = H j i) (y z : I → R) :
    bil H y z = bil H z y := by
  unfold bil
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i j]
  ring

theorem dual_bound {H : I → I → R} (hs : ∀ i j, H i j = H j i) (hp : PSD H)
    {i : I} {u : I → R} (hu : ∀ y, bil H y u = y i) (y : I → R) :
    y i ^ 2 ≤ bil H y y * u i := by
  have a : ∀ t, 0 ≤ bil H y y * (t*t) + (-2*y i)*t + u i := by
    intro t
    have b := hp (shift t y u)
    rw [bil_shift, bil_comm hs u y, hu, hu] at b
    linarith only [b]
  have b := discrim_le_zero a
  unfold discrim at b
  linarith only [b]

variable [DecidableEq I] [FloorRing R]

omit [IsStrictOrderedRing R] [FloorRing R] in
theorem PSD.diagonal {H : I → I → R} (h : PSD H) (i : I) : 0 ≤ H i i := by
  simpa [bil,delta,mul_ite] using h (delta i)

/-- The hypothesis expresses optimality after completing the square.
It is uniform in the centre, so also applies to any conditioned block. -/
theorem nearest_bound {H : I → I → R} (hs : ∀ i j, H i j = H j i) (hp : PSD H)
    {i : I} {u : I → R} (hu : ∀ y, bil H y u = y i)
    (c : I → R) (z : I → ℤ)
    (hz : ∀ w : I → ℤ, bil H (fun k => (z k : R) - c k) (fun k => (z k : R) - c k) ≤
      bil H (fun k => (w k : R) - c k) (fun k => (w k : R) - c k)) :
    4*((z i : R)-c i)^2 ≤ (∑ k, H k k) * u i := by
  have nn : 0 ≤ u i := (hu u) ▸ hp u
  obtain ⟨w,hw⟩ := round_quarter (on_axis H 0 0) hp.diagonal (-c) 0
  have hw' : bil H (fun k => (w k : R) - c k) (fun k => (w k : R) - c k) ≤
      (∑ k, H k k)/4 := by
    simpa [quad,bil,lin,sub_eq_add_neg,add_comm] using hw
  have m := mul_le_mul_of_nonneg_right ((hz w).trans hw') nn
  have d := dual_bound hs hp hu (fun k => (z k : R) - c k)
  linarith only [m,d]

def atQ (G : Matrix I I ℤ[X]) (x : ℤ) (i j : I) : ℚ := ↑(eval x (G i j) : ℤ)
def dual (G : Matrix I I ℤ[X]) (x : ℤ) (i k : I) : ℚ :=
  (↑(eval x (G.adjugate k i) : ℤ) : ℚ) / ↑(eval x G.det : ℤ)

theorem dual_id (G : Matrix I I ℤ[X]) (x : ℤ) (hx : eval x G.det ≠ 0) (i : I)
    (y : I → ℚ) : bil (atQ G x) y (dual G x i) = y i := by
  have hn : (↑(eval x G.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hx
  have h1 (j : I) : ∑ k, atQ G x j k * dual G x i k = if j = i then 1 else 0 := by
    have h := congrArg (eval x) (adj_column G i j)
    change eval x (∑ k, G j k * G.adjugate k i) = _ at h
    simp only [eval_finsetSum, eval_mul, apply_ite (eval x), eval_zero] at h
    simp only [atQ,dual, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, ← Int.cast_mul, ← Int.cast_sum,h]
    split <;> simp [hn]
  unfold bil
  have h2 (j : I) :
      ∑ k, atQ G x j k * y j * dual G x i k = y j * (if j = i then 1 else 0) := by
    rw [← h1,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp [h2]

end Squares.One
