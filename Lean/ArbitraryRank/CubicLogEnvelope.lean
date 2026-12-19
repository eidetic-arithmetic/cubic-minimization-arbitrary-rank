import CubicRationalHull

/-! Rational operators which preserve every rational relation on
the entries of a matrix after left multiplication. The orbit formula
expresses the matrix itself as a linear combination of such operators.
This gives the right-hand variations needed for inversion. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ : Type} [Fintype ι] {M T N : Op ι}

/-- A rational linear change of the rows preserves all relations. -/
def PreservesRows (M T : Op ι) : Prop :=
  RatMap T ∧ mat (T.comp M) ∈ hull (mat M)

/-- Left multiplication in entry coordinates. -/
def onRows (T : Op ι) : Op (ι × ι) where
  toFun X ij := T (fun i => X (i,ij.2)) ij.1
  map_add' _ _ := by funext ij;exact congrFun (T.map_add _ _) ij.1
  map_smul' _ _ := by funext ij;exact congrFun (T.map_smul _ _) ij.1

theorem onRows_mat (T N : Op ι) : onRows T (mat N) = mat (T.comp N) := rfl

theorem PreservesRows.left (h : PreservesRows M T) (hy : mat N ∈ hull (mat M)) :
    mat (T.comp N) ∈ hull (mat M) := by
  have hr : RatMap (onRows T) := fun _ hy ij => h.1 (fun _ => hy _) ij.1
  exact hull_le h.2 (hull_map hr hy)

structure LogEnvelope (M : Op ι) : Prop where
  inj : Function.Injective M
  expansion : ∃ (κ : Type) (_ : Fintype κ) (T : κ → Op ι) (b : Space κ),
    (∀ i, PreservesRows M (T i)) ∧ ∀ x, M x = ∑ i, b i • T i x

namespace LogEnvelope

theorem acts (h : LogEnvelope M) (V : Submodule ℝ* (Space ι))
    (hv : ∀ T, PreservesRows M T → ∀ x ∈ V, T x ∈ V) (x) (hx : x ∈ V) : M x ∈ V := by
  obtain ⟨κ,_,t,b,ht,he⟩ := h.expansion
  rw [he]
  exact V.sum_mem fun i _ => V.smul_mem _ (hv (t i) (ht i) x hx)

theorem left (h : LogEnvelope M) (hy : mat N ∈ hull (mat M)) :
    mat (M.comp N) ∈ hull (mat M) := by
  obtain ⟨κ,_,t,b,ht,he⟩ := h.expansion
  have eq : mat (M.comp N) = ∑ i, b i • mat ((t i).comp N) := by
    funext ij
    simp only [mat,LinearMap.comp_apply,he,Finset.sum_apply,Pi.smul_apply]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((ht i).left hy)

theorem identity (h : LogEnvelope M) :
    mat (LinearMap.id : Op ι) ∈ hull (mat M) := by
  let V := hull (mat M)
  have hs (X) (hx : X ∈ V) : onRows M X ∈ V := by
    rw [← mat_lin X,onRows_mat]
    exact h.left (by rw [mat_lin];exact hx)
  let L : V →ₗ[ℝ*] V := (onRows M).restrict hs
  have hi : Function.Injective L := by
    intro x y he
    have he' : onRows M x.val = onRows M y.val := congrArg Subtype.val he
    apply Subtype.ext
    funext ij
    exact congrFun (h.inj (a₁ := fun i => x.val (i,ij.2)) (a₂ := fun i => y.val (i,ij.2))
      (funext fun i => congrFun he' (i,ij.2))) ij.1
  obtain ⟨X,hX⟩ := LinearMap.injective_iff_surjective.mp hi ⟨mat M,hull_self _⟩
  have he : onRows M X.val = mat M := congrArg Subtype.val hX
  rw [← mat_lin X.val,onRows_mat] at he
  have he' : M.comp (lin X.val) = M := entries.injective he
  have eq : lin X.val = LinearMap.id :=
    LinearMap.ext fun v => h.inj (DFunLike.congr_fun he' v)
  rw [← eq,mat_lin]
  exact X.property

theorem right (h : LogEnvelope M) (ht : PreservesRows M T) :
    mat (M.comp T) ∈ hull (mat M) := h.left (ht.left h.identity)

end LogEnvelope
#print axioms LogEnvelope.right
end CubicMin
