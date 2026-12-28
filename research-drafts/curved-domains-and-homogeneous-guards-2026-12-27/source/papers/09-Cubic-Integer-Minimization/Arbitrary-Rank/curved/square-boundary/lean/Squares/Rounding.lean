import Squares.Model
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp

/-!
Endpoint rounding on an arbitrary translate of the integer grid. Only the
diagonal must be nonnegative. The finer bound with fractional parts works
even without that hypothesis. No inverse or spectral gap is required.
-/
noncomputable section
namespace Squares.One
variable {I R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The two-point mean cancels the linear term. -/
theorem adjacent {r : R} (h0 : 0 ≤ r) (h1 : r < 1) (b d : R) :
    b*(-r) + d*(-r)^2 ≤ d*r*(1-r) ∨ b*(1-r) + d*(1-r)^2 ≤ d*r*(1-r) := by
  by_contra! bad
  have left := mul_lt_mul_of_pos_left bad.1 (sub_pos.mpr h1)
  have right := mul_le_mul_of_nonneg_left bad.2.le h0
  linarith only [left, right]

variable [DecidableEq I]

def delta (i j : I) : R := if j = i then 1 else 0

def step (x : I → R) (i : I) (h : R) : I → R :=
  fun j => x j + h * delta i j

def Axis (f : (I → R) → R) (d : I → R) : Prop :=
  ∀ x i, ∃ b, ∀ h, f (step x i h) = f x + b*h + d i*h^2

variable [Fintype I]

def bil {K : Type} [Fintype K] (H : I → K → R) (x : I → R) (y : K → R) :=
  ∑ i, ∑ j, H i j * x i * y j

def lin (b x : I → R) := ∑ i, b i * x i

def quad (H : I → I → R) (b : I → R) (c : R) (x : I → R) :=
  bil H x x + 2 * lin b x + c

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem bil_step (H : I → I → R) (x : I → R) (i : I) (h : R) :
    bil H (step x i h) (step x i h) =
      bil H x x + (bil H x (delta i) + bil H (delta i) x) * h +
      bil H (delta i) (delta i) * h^2 := by
  simp only [bil, step, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem on_axis (H : I → I → R) (b : I → R) (c : R) :
    Axis (quad H b c) (fun i => H i i) := by
  intro x i
  refine ⟨bil H x (delta i) + bil H (delta i) x + 2*lin b (delta i), fun h => ?_⟩
  have linear : lin b (step x i h) = lin b x + lin b (delta i)*h := by
    simp only [lin, step, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have diag : bil H (delta i) (delta i) = H i i := by
    simp [bil, delta, mul_ite]
  unfold quad
  rw [bil_step, linear, diag]
  ring

variable [FloorRing R] {f : (I → R) → R} {d : I → R}

def loss (d p x : I → R) (i : I) :=
  d i * Int.fract (x i - p i) * (1 - Int.fract (x i - p i))

omit [Fintype I] in
theorem round_one (hf : Axis f d) (p x : I → R) (i : I) :
    ∃ h : R, (∃ z : ℤ, (step x i h) i = p i + z) ∧
      f (step x i h) ≤ f x + loss d p x i := by
  obtain ⟨b,hb⟩ := hf x i
  let r := Int.fract (x i-p i)
  let z := ⌊x i - p i⌋
  have hr : r = x i-p i-z := rfl
  rcases adjacent (Int.fract_nonneg (x i-p i)) (Int.fract_lt_one _) b (d i) with a | a
  · refine ⟨-r, ⟨z, ?_⟩, ?_⟩
    · simp only [step, delta, ↓reduceIte, hr]; ring
    · rw [hb, add_assoc]; exact add_le_add_right a _
  · refine ⟨1-r, ⟨z+1, ?_⟩, ?_⟩
    · simp only [step, delta, ↓reduceIte, hr, Int.cast_add, Int.cast_one]; ring
    · rw [hb, add_assoc]; exact add_le_add_right a _

omit [Fintype I] in
theorem round_some (hf : Axis f d) (p x : I → R) (s : Finset I) :
    ∃ y : I → R, (∀ i ∈ s, ∃ z : ℤ, y i = p i + z) ∧
      (∀ i ∉ s, y i = x i) ∧ f y ≤ f x + ∑ i ∈ s, loss d p x i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,done,fresh,h⟩ := ih
    obtain ⟨u,entry,cost⟩ := round_one hf p y i
    refine ⟨step y i u, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact entry
      · have ne : j ≠ i := by rintro rfl; contradiction
        simpa [step,delta,ne] using done j hj
    · intro j hj
      simp only [Finset.mem_insert, not_or] at hj
      simp [step,delta,hj.1,fresh _ hj.2]
    · rw [Finset.sum_insert hi]
      have e : loss d p y i = loss d p x i := by simp [loss, fresh _ hi]
      linarith only [h, cost, e]

theorem round_exact (hf : Axis f d) (p x : I → R) :
    ∃ z : I → ℤ, f (fun i => p i + z i) ≤ f x + ∑ i, loss d p x i := by
  obtain ⟨y,done,_,h⟩ := round_some hf p x Finset.univ
  choose z hz using fun i => done i (Finset.mem_univ i)
  exact ⟨z, by rwa [← funext hz]⟩

theorem round_quarter (hf : Axis f d) (hd : ∀ i, 0 ≤ d i) (p x : I → R) :
    ∃ z : I → ℤ, f (fun i => p i + z i) ≤ f x + (∑ i, d i) / 4 := by
  obtain ⟨z,h⟩ := round_exact hf p x
  refine ⟨z, h.trans (add_le_add_right ?_ _)⟩
  rw [le_div_iff₀ (by norm_num : (0:R) < 4), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have a := mul_nonneg (hd i) (sq_nonneg (2*Int.fract (x i-p i)-1))
  unfold loss
  linarith only [a]

theorem endpoint_bound (hf : Axis f d) (hd : ∀ i, 0 ≤ d i) (p : I → R) {m : R}
    (low : ∀ z : I → ℤ, m ≤ f (fun i => p i + z i)) (x : I → R) :
    m - (∑ i, d i)/4 ≤ f x := by
  obtain ⟨z,h⟩ := round_quarter hf hd p x
  exact sub_le_iff_le_add.mpr ((low z).trans h)

end Squares.One
