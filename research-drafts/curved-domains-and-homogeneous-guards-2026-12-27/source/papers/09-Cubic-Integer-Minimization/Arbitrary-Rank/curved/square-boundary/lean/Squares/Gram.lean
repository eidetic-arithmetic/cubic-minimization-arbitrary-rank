import Squares.Eventual
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
A polynomial Gram matrix over the integers, with positive semidefiniteness
tested only at sufficiently large integer parameters. Conditioning leaves
the degree inequality intact on every principal submatrix.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Matrix

variable {K I : Type} [Fintype K] [Fintype I]

def pair (H : Matrix K K ℤ[X]) (u v : K → ℤ[X]) :=
  ∑ k, ∑ l, H k l * u k * v l

def PositiveTail (H : Matrix K K ℤ[X]) :=
  ∀ᶠ x in atTop, ∀ v : K → ℤ, 0 ≤ ∑ k, ∑ l, eval x (H k l) * v k * v l

def PositiveTail.family {H : Matrix K K ℤ[X]} (h : PositiveTail H) :
    PositiveFamily (K → ℤ[X]) where
  Q v := pair H v v
  zero := by simp [pair]
  scaling a v := by
    simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  parallelogram u v := by
    simp only [pair, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  nonnegative v := h.mono fun x hx => by
    simp only [pair,eval_finsetSum,eval_mul]
    exact hx (fun i => eval x (v i))

theorem pair_left (H : Matrix K K ℤ[X]) (v : I → K → ℤ[X])
    (a : I → ℤ[X]) (u : K → ℤ[X]) :
    pair H (combination v a) u = ∑ i, a i * pair H (v i) u := by
  simp only [pair, combination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem pair_right (H : Matrix K K ℤ[X]) (u : K → ℤ[X])
    (v : I → K → ℤ[X]) (a : I → ℤ[X]) :
    pair H u (combination v a) = ∑ i, pair H u (v i) * a i := by
  simp only [pair, combination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  ring

def gram (H : Matrix K K ℤ[X]) (v : I → K → ℤ[X]) : Matrix I I ℤ[X] :=
  Matrix.of fun i j => pair H (v i) (v j)

def Predictable (G : Matrix I I ℤ[X]) :=
  ∀ (a : I → ℤ[X]) (i : I), width ((a i)^2 * G i i) ≤ width (a ⬝ᵥ (G *ᵥ a))

theorem gram_rule {H : Matrix K K ℤ[X]} (h : PositiveTail H)
    {v : I → K → ℤ[X]} (hv : h.family.size.Reduced v) : Predictable (gram H v) := by
  intro a i
  have h1 := hv a i
  change width (h.family.Q (a i • v i)) ≤ width (pair H (combination v a) (combination v a)) at h1
  rw [h.family.scaling, pair_left] at h1
  simp only [pair_right] at h1
  exact h1

theorem Size.Reduced.principal {W : Type} [AddCommGroup W] [Module ℤ[X] W]
    {H : Size W} {v : I → W} (hv : H.Reduced v)
    (p : I → Prop) [DecidablePred p] : H.Reduced (fun i : Subtype p => v i) := by
  intro a i
  let b (j : I) := if h : p j then a ⟨j,h⟩ else 0
  have eq : combination v b = combination (fun j : Subtype p => v j) a := by
    unfold combination
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    have h0 : ∑ j : {j // ¬ p j}, b j • v j = 0 :=
      Finset.sum_eq_zero (fun j _ => by simp [b,j.property])
    rw [h0,add_zero]
    exact Finset.sum_congr rfl fun j _ => by simp [b,j.property]
  have h1 := hv b i
  rw [eq] at h1
  simpa [b,i.property] using h1

/-- One integral finite-index cover suffices before every conditioning step. -/
theorem all_principal {H : Matrix K K ℤ[X]} (h : PositiveTail H) :
    ∃ v : K → K → ℤ[X], Full v ∧ (∀ p : K → Prop, ∀ [DecidablePred p],
      Predictable (gram H (fun i : Subtype p => v i))) ∧
      ∀ i, width (pair H (v i) (v i)) ≤ width (H i i) := by
  classical
  obtain ⟨v,hv,hr,hl⟩ := h.family.size.exists_reduced _ (axes_full (I := K))
  refine ⟨v,hv,fun p _ => gram_rule h (hr.principal p),fun i => ?_⟩
  have hi := hl i
  change width (pair H (v i) (v i)) ≤ width (pair H (axes i) (axes i)) at hi
  simpa [pair,axes] using hi

end Squares.One
