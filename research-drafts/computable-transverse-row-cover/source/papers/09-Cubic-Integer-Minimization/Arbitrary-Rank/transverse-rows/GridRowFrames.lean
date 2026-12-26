import GridRowSubspace

/-! Build the actual at-infinity frame list over a normal number field.
Every chosen place recovers the fixed embedding on integer vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

namespace GridRow

open NumberField Module
open EffectiveSubspace.Arithmetic.Roth.Subspace
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Normal ℚ K]

private def placeAutomorphism (w : InfinitePlace K) (e : K →+* ℂ) : K ≃ₐ[ℚ] K := by
  letI : Algebra K ℂ := w.embedding.toAlgebra
  letI : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    change (algebraMap ℚ ℂ) q = w.embedding ((algebraMap ℚ K) q)
    simp
  exact e.toRatAlgHom.restrictNormal' K

private theorem placeAutomorphism_apply (w : InfinitePlace K) (e : K →+* ℂ) (a : K) :
    w.embedding (placeAutomorphism w e a) = e a := by
  let : Algebra K ℂ := w.embedding.toAlgebra
  let : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    change (algebraMap ℚ ℂ) q = w.embedding ((algebraMap ℚ K) q)
    simp
  exact e.toRatAlgHom.restrictNormal_commutes K a

omit [Normal ℚ K] in
private theorem conjugate_dot {s : ℕ} (σ : K ≃ₐ[ℚ] K) (f : Fin s → K) (z : Fin s → ℤ) :
    (σ ∘ f) ⬝ᵥ intVec z = σ (f ⬝ᵥ intVec z) := by
  simp [dotProduct, intVec, map_sum, map_mul]

omit [Normal ℚ K] in
private theorem conjugate_independent {s : ℕ} (σ : K ≃ₐ[ℚ] K) {F : Fin s → Fin s → K}
    (hF : LinearIndependent K F) : LinearIndependent K (fun i => σ ∘ F i) := by
  rw [Fintype.linearIndependent_iff] at hF ⊢
  intro g hg i
  have he : ∑ j : Fin s, σ.symm (g j) • F j = 0 := by
    funext k
    have h := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    simpa [map_sum, map_mul] using congrArg σ.symm h
  exact σ.symm.map_eq_zero_iff.mp (hF _ he i)

omit [Normal ℚ K] in
private theorem frame_count {s degree : ℕ} (hd : finrank ℚ K ≤ degree) :
    Fintype.card (InfinitePlace K × Fin s) ≤ s * degree := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm s]
  apply Nat.mul_le_mul_right
  refine le_trans ?_ hd
  rw [← InfinitePlace.sum_mult_eq]
  have hcount := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : InfinitePlace K => (1 : ℕ))
    (g := InfinitePlace.mult) (fun w _ => InfinitePlace.mult_pos (w := w))
  simpa using hcount

private theorem singleBound_mono {s a b d e t : ℕ} (hR : a ≤ b) (hd : d ≤ e) :
    singleBound s a d t ≤ singleBound s b e t := by
  unfold singleBound
  gcongr

/-- The AAC height conclusion for the frame at a chosen embedding.
`form_bound` and `disc_bound` are the two arithmetic budgets from the algebraic input.
No lattice-point or row-cover predicate is assumed. -/
theorem short_of_normal_subspace {s parameter degree formHeightCap discrCap cap : ℕ}
    (subspace : EffectiveSubspace.Statement) (hs : 2 ≤ s)
    (embedding : K →+* ℂ) (F : Fin s → Fin s → K)
    (independent : LinearIndependent K F)
    (degree_le : finrank ℚ K ≤ degree)
    (form_bound : ∀ (σ : K ≃ₐ[ℚ] K) i, formHeight (σ ∘ F i) ≤ (formHeightCap : ℝ))
    (disc_bound : Real.log |(discr K : ℝ)| ≤ (discrCap : ℝ))
    (small_cap : Real.exp (singleBound s (s * degree) degree parameter *
      (1 + (formHeightCap : ℝ) + discrCap)) ≤ (cap : ℝ))
    (large_cap : traceLimit degree s (degree * (4 ^ s * (s + 1) ^ 2 * (1 + formHeightCap))) ≤ cap)
    {δ : ℝ} (saving_le : 1 / ((parameter : ℝ) + 1) ≤ δ)
    {z : Fin s → ℤ} (hz : z ≠ 0) {M : ℝ}
    (hM : ∀ i, |(z i : ℝ)| ≤ M)
    (test : raw embedding F z * M ^ δ ≤ 1) : Short z cap := by
  let : NeZero s := ⟨by omega⟩
  let R := Fintype.card (InfinitePlace K × Fin s)
  let labels : InfinitePlace K × Fin s ≃ Fin R := Fintype.equivFin _
  let L (j : Fin R) : Fin s → K :=
    placeAutomorphism (labels.symm j).1 embedding ∘ F (labels.symm j).2
  let fI (w : InfinitePlace K) (i : Fin s) : Fin R := labels (w, i)
  let fF (_ : FinitePlace K) (i : Fin s) : Fin R := labels (Classical.arbitrary _, i)
  have hf (w : InfinitePlace K) (i : Fin s) :
      L (fI w i) = placeAutomorphism w embedding ∘ F i := by simp [L, fI]
  have hframes : Frames L ∅ fI fF := by
    refine ⟨fun w => ?_, by simp⟩
    simp_rw [hf]
    exact conjugate_independent _ independent
  have restore (w : InfinitePlace K) (i : Fin s) (a : Fin s → ℤ) :
      w (L (fI w i) ⬝ᵥ intVec a) = ‖embedding (F i ⬝ᵥ intVec a)‖ := by
    rw [hf, conjugate_dot, ← w.norm_embedding_eq, placeAutomorphism_apply]
  have hL : listHeight L ≤ (formHeightCap : ℝ) := by
    let : Nonempty (Fin R) := ⟨labels (Classical.arbitrary _, 0)⟩
    exact ciSup_le fun j => form_bound _ _
  let outHeight := 4 ^ s * (s + 1) ^ 2 * (1 + formHeightCap)
  have hOutput : 4 ^ s * (s + 1) ^ 2 * (1 + listHeight L) ≤ (outHeight : ℝ) := by
    unfold outHeight
    push_cast
    exact mul_le_mul_of_nonneg_left (add_le_add_right hL _) (by positivity)
  have hSum : 1 + listHeight L + Real.log |(discr K : ℝ)| ≤ 1 + (formHeightCap : ℝ) + discrCap :=
    add_le_add (add_le_add_right hL _) disc_bound
  have hSmall : Real.exp (singleBound s R (finrank ℚ K) parameter *
      (1 + listHeight L + Real.log |(discr K : ℝ)|)) ≤ (cap : ℝ) := by
    apply le_trans _ small_cap
    rw [Real.exp_le_exp]
    calc
      _ ≤ (singleBound s R (finrank ℚ K) parameter : ℝ) * (1 + (formHeightCap : ℝ) + discrCap) :=
        mul_le_mul_of_nonneg_left hSum (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (singleBound_mono (frame_count (s := s) degree_le) degree_le)) (by positivity)
  exact short_of_subspace subspace hs embedding F L fI fF hframes restore degree_le
    hOutput hSmall large_cap saving_le hz hM test

#print axioms short_of_normal_subspace

end GridRow
