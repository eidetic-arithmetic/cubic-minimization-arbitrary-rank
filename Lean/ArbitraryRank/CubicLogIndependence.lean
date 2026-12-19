import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CubicPrescribe
import CubicRationalHull

/-! The only transcendence input to the direction argument is the
real logarithm case of Schanuel, stated here on a finite family in
the standard copy of the reals. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

def IsRealLog (x : ℝ*) : Prop := ∃ r : ℝ, x = ↑r ∧ Alg ↑(Real.exp r)

def RealLogIndependence : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : Space ι), (∀ i, IsRealLog (x i)) →
    LinearIndependent ℚ x → AlgebraicIndependent ℚ x

variable {ι : Type} [Fintype ι] {x y : Space ι}

theorem RealLogIndependence.derivative (S : RealLogIndependence) (hx : ∀ i, IsRealLog (x i))
    (hy : y ∈ hull x) : ∃ δ : Delta, δ.vec x = y := by
  classical
  obtain ⟨κ,a,ha,he,hi⟩ := exists_linearIndependent' ℚ x
  let : Fintype κ := Fintype.ofInjective a ha
  obtain ⟨δ,hd⟩ := Delta.prescribed (S (x ∘ a) (fun _ => hx _) hi) (y ∘ a)
  refine ⟨δ,funext fun j => ?_⟩
  have hm : x j ∈ Submodule.span ℚ (Set.range (x ∘ a)) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hm
  have hh : ∑ i, b i • δ.vec x (a i) = δ.vec x j := hull_relation (a := a) (hull_delta x δ) hb
  rw [← hh,← hull_relation (a := a) hy hb]
  exact Finset.sum_congr rfl fun i _ => congrArg (b i • ·) (hd i)

#print axioms RealLogIndependence.derivative
end CubicMin
