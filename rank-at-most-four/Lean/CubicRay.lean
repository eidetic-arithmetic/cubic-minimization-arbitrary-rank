import Mathlib

/-! The polar form of a cubic, its restriction to a ray, and one
finite-generator step in the unboundedness decision. -/
namespace CubicRay

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Symmetric Taylor data. Homogeneous parts include their coefficients
(no factorials are absorbed into the evaluations below). -/
structure Data (V : Type*) [AddCommGroup V] [Module ℝ V] where
  cubic : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  swap₁₂ : ∀ x y z, cubic x y z = cubic y x z
  swap₂₃ : ∀ x y z, cubic x y z = cubic x z y
  quadratic : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  swapQ : ∀ x y, quadratic x y = quadratic y x
  linear : V →ₗ[ℝ] ℝ
  constant : ℝ

namespace Data

variable (F : Data V)

def eval (x : V) : ℝ :=
  F.cubic x x x + F.quadratic x x + F.linear x + F.constant

def slope (w d : V) : ℝ :=
  3 * F.cubic d w w + 2 * F.quadratic d w + F.linear d

def second (w d : V) : ℝ :=
  3 * F.cubic d d w + F.quadratic d d

theorem expand (w d : V) (t : ℝ) :
    F.eval (w + t • d) = F.eval w + t * F.slope w d +
      t^2 * F.second w d + t^3 * F.cubic d d d := by
  simp only [eval, slope, second, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [F.swap₁₂ w d w, F.swap₂₃ w w d, F.swap₁₂ w d w,
    F.swap₁₂ w d d, F.swap₂₃ d w d, F.swapQ w d]
  ring

/-- A real descending ray supplies arbitrarily low real values.
The lattice transfer is a separate thin-ray theorem. -/
theorem affine_descent (w d : V) (hC : F.cubic d d d = 0)
    (h₂ : F.second w d = 0) (hb : F.slope w d < 0) (B : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ F.eval (w + t • d) < B := by
  let a := -F.slope w d
  have ha : 0 < a := neg_pos.mpr hb
  refine ⟨max 0 ((F.eval w - B + 1) / a), le_max_left _ _, ?_⟩
  have h := (div_le_iff₀ ha).mp (le_max_right 0 ((F.eval w - B + 1)/a))
  rw [F.expand, hC, h₂]
  dsimp [a] at h ⊢
  linarith

theorem symmetric_difference (x v : V) :
    F.eval (x + v) + F.eval (x - v) - 2 * F.eval x = 2 * F.second x v := by
  have hp := F.expand x v 1
  have hm := F.expand x v (-1)
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at hp hm
  linarith

/-- For a fixed base point the surviving linear coefficient is a linear
functional of the direction. -/
def slopeMap (w : V) : V →ₗ[ℝ] ℝ where
  toFun := F.slope w
  map_add' x y := by simp only [slope, map_add, LinearMap.add_apply]; ring
  map_smul' c x := by simp only [slope, map_smul, LinearMap.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

theorem generator_witness {ι : Type*} [Fintype ι]
    (b : V →ₗ[ℝ] ℝ) (v : ι → V) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : b (∑ i, c i • v i) < 0) : ∃ i, b (v i) < 0 := by
  by_contra! hn
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hn i))) h

theorem negative_slope_on_generator {ι : Type*} [Fintype ι]
    (w : V) (v : ι → V) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : F.slope w (∑ i, c i • v i) < 0) : ∃ i, F.slope w (v i) < 0 :=
  generator_witness (F.slopeMap w) v c hc h

end Data

/-- Once the arithmetic has supplied a finite search set and strict height
descent off it, a minimum on that set is global. -/
theorem finite_descent {X A : Type*} [LinearOrder A]
    (f : X → A) (height : X → ℕ) (S : Finset X)
    (step : ∀ x, x ∉ S → ∃ y, height y < height x ∧ f y ≤ f x)
    (start : X) : ∃ m ∈ S, ∀ x, f m ≤ f x := by
  classical
  have reach : ∀ x, ∃ y ∈ S, f y ≤ f x := by
    intro x
    induction x using (measure height).wf.induction with
    | h x ih =>
      by_cases inside : x ∈ S
      · exact ⟨x, inside, le_rfl⟩
      · obtain ⟨y, smaller, cheaper⟩ := step x inside
        obtain ⟨z, hz, good⟩ := ih y smaller
        exact ⟨z, hz, good.trans cheaper⟩
  obtain ⟨a, ha, _⟩ := reach start
  obtain ⟨m, hm, best⟩ := Finset.exists_min_image S f ⟨a,ha⟩
  refine ⟨m, hm, fun x => ?_⟩
  obtain ⟨y, hy, good⟩ := reach x
  exact (best y hy).trans good

end CubicRay

open MvPolynomial
namespace CubicRay.Data
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] (F : CubicRay.Data V)

/-- The coordinate polynomial on the span of a finite list of generators. -/
noncomputable def coordinatePolynomial (v : ι → V) : MvPolynomial ι ℝ :=
  (∑ i, ∑ j, ∑ k, C (F.cubic (v i) (v j) (v k)) * X i * X j * X k) +
  (∑ i, ∑ j, C (F.quadratic (v i) (v j)) * X i * X j) +
  (∑ i, C (F.linear (v i)) * X i) + C F.constant

theorem coordinatePolynomial_eval (v : ι → V) (x : ι → ℝ) :
    MvPolynomial.eval x (F.coordinatePolynomial v) = F.eval (∑ i, x i • v i) := by
  classical
  have reverse (a b c : V) : F.cubic a b c = F.cubic c b a :=
    (F.swap₁₂ a b c).trans ((F.swap₂₃ b a c).trans (F.swap₁₂ b c a))
  simp only [coordinatePolynomial, eval, map_add, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc, reverse, F.swapQ]

end CubicRay.Data
