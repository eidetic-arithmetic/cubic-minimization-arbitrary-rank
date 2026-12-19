import CubicExplicitMinimize
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Specialize the complex Schanuel statement to the standard logarithms
used by the uniform optimizer. The external theorem is a parameter. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Galois

/-- Statement of OAI.NumberTheory.Transcendence.schanuel, with the
implicit cardinal cast made explicit. -/
def ComplexSchanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem ComplexSchanuel.independent (H : ComplexSchanuel) {n : ℕ}
    (z : Fin n → ℂ) (hz : LinearIndependent ℚ z)
    (ha : ∀ i, IsAlgebraic ℚ (Complex.exp (z i))) : AlgebraicIndependent ℚ z := by
  let s := Set.range z ∪ Set.range (Complex.exp ∘ z)
  let K := IntermediateField.adjoin ℚ s
  let w : Fin n → K := fun i =>
    ⟨z i, IntermediateField.subset_adjoin ℚ s (Or.inl ⟨i,rfl⟩)⟩
  let B := Algebra.adjoin ℚ (Set.range w)
  have liftQ : ∀ a : K, IsAlgebraic ℚ a → IsAlgebraic B a :=
    fun _ h => h.extendScalars (algebraMap ℚ B).injective
  have : Algebra.IsAlgebraic B K := by
    constructor
    rintro ⟨x,hx⟩
    refine IntermediateField.adjoin_induction ℚ (s := s)
      (motive := fun a h => IsAlgebraic B (⟨a,h⟩ : K)) ?_ ?_ ?_ ?_ ?_ hx
    · rintro a (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact isAlgebraic_algebraMap (R := B) (A := K)
          (⟨w i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : B)
      · apply liftQ
        apply pull_alg K.val
        exact ha i
    · intro q
      exact liftQ _ (isAlgebraic_algebraMap (A := K) q)
    · intro a b ha hb h1 h2
      have hsum := IsAlgebraic.add (R := B) (S := K) (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) h1 h2
      exact hsum
    · intro a ha h1
      have hi := IsAlgebraic.inv (R := B) (K := K) (x := ⟨a,ha⟩) h1
      exact hi
    · intro a b ha hb h1 h2
      have hp := IsAlgebraic.mul (R := B) (S := K) (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) h1 h2
      exact hp
  have hdeg : Cardinal.mk (Fin n) ≤ Algebra.trdeg ℚ K := by
    simpa only [Cardinal.mk_fin] using H n z hz
  have hw := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ w hdeg
  have h := hw.1.map' (f := K.val) K.val.injective
  exact h

theorem ComplexSchanuel.realLogs (H : ComplexSchanuel) : RealLogIndependence := by
  intro ι inst x hx hi
  choose r hr he using hx
  have ex : x = realH ∘ r := funext hr
  rw [ex] at hi ⊢
  have hr' : LinearIndependent ℚ r := LinearIndependent.of_comp realH.toLinearMap hi
  let e := Fintype.equivFin ι
  have hc : LinearIndependent ℚ (realC ∘ r) :=
    hr'.map' realC.toLinearMap (LinearMap.ker_eq_bot.mpr realC.injective)
  have h := H.independent ((realC ∘ r) ∘ e.symm) (hc.comp e.symm e.symm.injective)
    (by
      intro i
      change IsAlgebraic ℚ (Complex.exp ↑(r (e.symm i)))
      rw [← Complex.ofReal_exp]
      exact (pull_alg realH (x := Real.exp (r (e.symm i)))
        (alg_iff.mp (he (e.symm i))).2).algHom realC)
  have h' : AlgebraicIndependent ℚ (realC ∘ r) := by
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
      h.comp e e.injective
  exact (AlgebraicIndependent.of_comp realC h').map' realH.injective

open Machine

/-- Uniform optimizer with the complex conjecture in place of the real-log input. -/
theorem ComplexSchanuel.minimize (H : ComplexSchanuel) (A : EffectiveSubspace.Statement) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ {n : ℕ} (q : Input n),
      q.correct (readVerdict n (f (packInput q))) :=
  Explicit.minimize A H.realLogs

/-- Uniform rational threshold test under the same two assumptions. -/
theorem ComplexSchanuel.below (H : ComplexSchanuel) (A : EffectiveSubspace.Statement) :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ {n : ℕ} (q : Input n) (t : ℚ),
      f (packBelow q t) = true ↔ ∃ x, q.feasible x ∧ q.value x ≤ t :=
  Explicit.below A H.realLogs

#print axioms ComplexSchanuel.minimize
#print axioms ComplexSchanuel.below
#print axioms ComplexSchanuel.realLogs
end CubicMin
