import Squares.HeightIdentity

/-! Adjacent rounding in the two blocks at the comparison height. -/
noncomputable section
namespace Squares.One
variable {I K R : Type} [Field R] [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

omit [DecidableEq K] in
theorem bil_left_step (H : I → K → R) (x : I → R) (y : K → R) (i : I) (h : R) :
    bil H (step x i h) y = bil H x y + bil H (delta i) y*h := by
  simp only [bil, step, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [DecidableEq I] in
theorem bil_right_step (H : I → K → R) (x : I → R) (y : K → R) (i : K) (h : R) :
    bil H x (step y i h) = bil H x y + bil H x (delta i)*h := by
  simp only [bil, step, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem lin_step (b x : I → R) (i : I) (h : R) :
    lin b (step x i h) = lin b x + lin b (delta i)*h := by
  simp only [lin, step, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem entry (H : I → I → R) (i : I) : bil H (delta i) (delta i) = H i i := by
  simp [bil, delta, mul_ite]

namespace Normal
variable (F : Normal I K R)

def diagonal (s : R) (i : I) := s * F.A i i + F.B i i
def trace (s : R) := (∑ i, F.diagonal s i) + ∑ j, F.C j j

omit [DecidableEq K] in
theorem first_axis (s : R) (u : K → R) : Axis (fun w => F.value s w u) (F.diagonal s) := by
  intro w i
  refine ⟨2*(s*lin F.l (delta i) + lin F.r (delta i)) +
    s*(bil F.A w (delta i) + bil F.A (delta i) w) +
    bil F.B w (delta i) + bil F.B (delta i) w + 2*bil F.D (delta i) u, fun h => ?_⟩
  simp only [value, lin_step, bil_step, entry, bil_left_step F.D, diagonal]
  ring

omit [DecidableEq I] in
theorem second_axis (s : R) (w : I → R) : Axis (F.value s w) (fun i => F.C i i) := by
  intro u i
  refine ⟨2*(s*lin F.l' (delta i) + lin F.r' (delta i)) + 2*bil F.D w (delta i) +
    bil F.C u (delta i) + bil F.C (delta i) u, fun h => ?_⟩
  simp only [value, lin_step, bil_step, entry, bil_right_step F.D]
  ring

variable [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R]

def GridBound (F : Normal I K R) (s m : R) (w₀ : I → R) (u₀ : K → R) :=
  ∀ (i : I → ℤ) (j : K → ℤ), m ≤ F.value s (fun k => w₀ k+i k) (fun k => u₀ k+j k)

theorem real_bound {s m : R} {w₀ : I → R} {u₀ : K → R}
    (grid : F.GridBound s m w₀ u₀) (h₁ : ∀ i, 0 ≤ F.diagonal s i) (h₂ : ∀ i, 0 ≤ F.C i i)
    (w : I → R) (u : K → R) : m - F.trace s / 4 ≤ F.value s w u := by
  obtain ⟨i,hi⟩ := round_quarter (F.first_axis s u) h₁ w₀ w
  obtain ⟨j,hj⟩ := round_quarter (F.second_axis s (fun k => w₀ k+i k)) h₂ u₀ u
  unfold trace
  linarith only [hi,hj,grid i j]

end Normal
end Squares.One
