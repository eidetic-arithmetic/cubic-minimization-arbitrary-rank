import CubicExplicitStatement

/-! Enumerate arbitrary finite sets of rows and coordinates. Keep the same product and the same relative height. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {ι κ : Type} [Fintype ι] [Fintype κ]


open EffectiveSubspace.Arithmetic.Roth.Subspace
variable {r R : ℕ}

omit [NumberField K] in
theorem along_equiv (e : ι ≃ κ) (x : ι → K) (y : κ → K) :
    x ⬝ᵥ (y ∘ e) = (x ∘ e.symm) ⬝ᵥ y := by
  exact Fintype.sum_equiv e _ _ fun i => by simp

omit [NumberField K] [Fintype ι] [Fintype κ] in
theorem ne_comp (e : ι ≃ κ) {x : κ → K} (h : x ≠ 0) : x ∘ e ≠ 0 := by
  intro he
  exact h (funext fun i => by simpa using congrFun he (e.symm i))

def normAt (v : AbsoluteValue K ℝ) (x : ι → K) : ℝ := ⨆ i, v (x i)

omit [NumberField K] in
theorem norm_pos (v : AbsoluteValue K ℝ) {x : ι → K} (h : x ≠ 0) :
    0 < normAt v x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact (v.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun j => v (x j))) i)

def tested (L : κ → ι → K) (T : Finset (FinitePlace K))
    (p : InfinitePlace K → ι → κ) (q : FinitePlace K → ι → κ) (x : ι → K) :=
  (∏ w : InfinitePlace K, ∏ i, (w (L (p w i) ⬝ᵥ x) / normAt w.val x) ^ w.mult) *
    ∏ v ∈ T, ∏ i, v (L (q v i) ⬝ᵥ x) / normAt v.val x

omit [Fintype κ] in
theorem relabel (L : κ → ι → K) (T : Finset (FinitePlace K))
    (p : InfinitePlace K → ι → κ) (q : FinitePlace K → ι → κ) (x : ι → K)
    (e : Fin r ≃ ι) (a : Fin R ≃ κ) :
    leftHandSide (fun i => L (a i) ∘ e) T
      (fun w => a.symm ∘ p w ∘ e) (fun v => a.symm ∘ q v ∘ e) (x ∘ e) = tested L T p q x := by
  have norm (v : AbsoluteValue K ℝ) : (⨆ i, v ((x ∘ e) i)) = normAt v x :=
    e.iSup_comp (g := fun i => v (x i))
  have dot (j : κ) : (L (a (a.symm j)) ∘ e) ⬝ᵥ (x ∘ e) = L j ⬝ᵥ x := by
    rw [along_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,a.apply_symm_apply]
  rw [leftHandSide,tested]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => Fintype.prod_equiv e _ _ fun i => ?_
    dsimp only [Function.comp_apply]
    rw [dot]
    exact congrArg (fun t => (_ / t)^w.mult) (norm w.val)
  · refine Finset.prod_congr rfl fun v _ => Fintype.prod_equiv e _ _ fun i => ?_
    dsimp only [Function.comp_apply]
    rw [dot]
    exact congrArg (fun t => _ / t) (norm v.val)

omit [NumberField K] [Fintype ι] [Fintype κ] in
theorem relabel_linear (L : κ → ι → K) (p : ι → κ) (h : LinearIndependent K (L ∘ p))
    (e : Fin r ≃ ι) (a : Fin R ≃ κ) :
    LinearIndependent K (fun i => L (a ((a.symm ∘ p ∘ e) i)) ∘ e) := by
  let f := LinearEquiv.funCongrLeft K K e
  have hh := (h.comp e e.injective).map' f.toLinearMap (LinearEquiv.ker f)
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  exact hh

#print axioms relabel
end CubicMin.Explicit
