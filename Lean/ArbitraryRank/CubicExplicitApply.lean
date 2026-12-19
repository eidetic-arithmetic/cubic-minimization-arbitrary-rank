import CubicExplicitBound

/-! The input A either bounds the relative height or produces a short equation. The number of finite places does not enter separately. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {ι κ : Type} [Fintype ι] [Fintype κ]


open EffectiveSubspace.Arithmetic.Roth.Subspace
open Fintype (card)

theorem apply_bound (A : EffectiveSubspace.Statement) {b n : ℕ} (h : Data K b)
    (hn : n ≤ b) (hr : card ι ≤ b) (hR : card κ ≤ b) (h₂ : 2 ≤ card ι)
    (L : κ → ι → K) (hh : ∀ j, ∑ i, logHeight₁ (L j i) ≤ b)
    (T : Finset (FinitePlace K)) (ht : price T ≤ b)
    (p : InfinitePlace K → ι → κ) (q : FinitePlace K → ι → κ)
    (hp : ∀ w, LinearIndependent K (L ∘ p w)) (hq : ∀ v ∈ T, LinearIndependent K (L ∘ q v))
    (x : ι → K) (hx : x ≠ 0)
    (he : tested L T p q x ≤ Real.exp (-(card ι + 1 / ((n:ℝ)+1)) * logHeight x)) :
    logHeight x ≤ cut b ∨ ∃ y : ι → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y ≤ cut b := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty κ := ⟨p (Classical.arbitrary _) (Classical.arbitrary _)⟩
  let e := (Fintype.equivFin ι).symm
  let a := (Fintype.equivFin κ).symm
  let M := fun j => L (a j) ∘ e
  let u := fun w => a.symm ∘ p w ∘ e
  let v := fun w => a.symm ∘ q w ∘ e
  have hf : Frames M T u v := ⟨fun w => relabel_linear _ _ (hp w) e a,
    fun w hw => relabel_linear _ _ (hq w hw) e a⟩
  have hl : listHeight M ≤ b := by
    refine ciSup_le fun j => (form_bound _).trans ?_
    exact (e.sum_comp fun i => logHeight₁ (L (a j) i)).trans_le (hh _)
  have hok := ne_comp e hx
  have hid : (finrank ℚ K : ℝ) * affineHeight (x ∘ e) = logHeight x :=
    (absolute_cancel hok).trans (logHeight_comp_equiv ..)
  have hp' : leftHandSide M T u v (x ∘ e) ≤ Real.exp (-(card ι + 1/((n:ℝ)+1)) *
      finrank ℚ K * affineHeight (x ∘ e)) := by
    rw [mul_assoc,hid]
    exact (relabel L T p q x e a).trans_le he
  apply or_iff_not_imp_left.mpr
  intro hbig
  have hb := cut_est h hn hr hR hl ht
  have hs := hb.1.trans_lt (lt_of_not_ge hbig)
  rw [← hid] at hs
  obtain ⟨y,hy,hyx,hy'⟩ := A _ _ n K M T u v h₂ hf _ hok hp'
    (lt_of_mul_lt_mul_left hs (Nat.cast_nonneg _))
  refine ⟨y ∘ e.symm,ne_comp e.symm hy,(along_equiv e y x).symm.trans hyx,?_⟩
  rw [logHeight_comp_equiv,← absolute_cancel hy]
  exact (mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg _)).trans hb.2

#print axioms apply_bound
end CubicMin.Explicit
