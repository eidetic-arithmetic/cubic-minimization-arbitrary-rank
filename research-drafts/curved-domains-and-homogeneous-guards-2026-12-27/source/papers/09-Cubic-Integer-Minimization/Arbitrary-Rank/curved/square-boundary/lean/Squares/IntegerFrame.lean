import Squares.Singleton
import Squares.RationalHeight
import Mathlib.LinearAlgebra.FreeModule.PID

/-! An integral affine parametrization of a lattice or one of its cosets. -/
noncomputable section
namespace Squares.One.Lattice
open MvPolynomial Set

variable {I J K : Type} [Fintype I]

/-- The basis vectors are in the original lattice. -/
theorem basis (S : Submodule ℤ (I → ℤ)) :
    ∃ n : ℕ, ∃ B : (Fin n → ℤ) →ₗ[ℤ] (I → ℤ), Function.Injective B ∧
      ∀ x, x ∈ S ↔ ∃ y, B y = x := by
  obtain ⟨n,⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ I) S
  let e := b.equivFun.symm
  refine ⟨n,S.subtype.comp e.toLinearMap,fun x y h => e.injective (Subtype.ext h),?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  rintro ⟨y,rfl⟩
  exact (e y).property

theorem affine_polynomials (g : (I → ℤ) → J → ℤ)
    (h : ∀ x y, g (x+y) + g 0 = g x + g y) :
    ∃ A : J → MvPolynomial I ℤ, (∀ j, (A j).totalDegree ≤ 1) ∧ point A = g := by
  classical
  let L : (I → ℤ) →+ J → ℤ :=
    { toFun := fun z => g z - g 0
      map_zero' := sub_self _
      map_add' := fun u v => by
        have e := h u v
        change g (u+v) - g 0 = g u - g 0 + (g v - g 0)
        rw [eq_sub_iff_add_eq.mpr e]
        abel }
  let e := fun i : I => (Pi.single i 1 : I → ℤ)
  let A := fun j => C (g 0 j) + ∑ i, C (L (e i) j) * X i
  refine ⟨A,fun j => ?_,?_⟩
  · apply (totalDegree_add _ _).trans
    refine max_le (by rw [totalDegree_C]; decide) (totalDegree_finsetSum_le ?_)
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  funext z j
  have eq : ∑ i, (z i) • e i = z := by
    simp only [e,← Pi.single_smul]
    simpa using Finset.univ_sum_single z
  have expand : (∑ i, L (e i) j * z i) = L z j := by
    conv_rhs => rw [← eq]
    rw [map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,Pi.smul_apply,smul_eq_mul,mul_comm]
  simp only [point,A,map_add,map_sum,map_mul,eval_C,eval_X]
  rw [expand]
  change g 0 j + (g z j - g 0 j) = g z j
  abel

theorem push {D : Set (I → ℤ)} {g : (I → ℤ) → J → ℤ} {f : MvPolynomial J ℤ}
    (hf : f.totalDegree ≤ 3) (ha : ∀ x y, g (x+y) + g 0 = g x + g y)
    (inj : Faithful D g)
    (ok : ∀ p : MvPolynomial I ℤ, p.totalDegree ≤ 3 → Resolved D (fun z => eval z p)) :
    Resolved (g '' D) (fun z => eval z f) := by
  obtain ⟨A,hA,hg⟩ := affine_polynomials g ha
  rw [← hg] at inj ⊢
  apply (ok _ ((substitution_degree A hA f).trans hf)).transport inj (maps_paths A)
  exact substitute_eval A f

end Squares.One.Lattice

namespace Squares.One.Cubic
open Set Squares.One.Lattice

variable {I J : Type}

def frame (o p u : J → ℤ) (B : (I → ℤ) →ₗ[ℤ] (J → ℤ)) (z : Var I → ℤ) :=
  o + (z .x) • p + (z .t) • u + B (fun i => z (.free i))

theorem frame_affine (o p u : J → ℤ) (B : (I → ℤ) →ₗ[ℤ] (J → ℤ))
    (z w : Var I → ℤ) :
    frame o p u B (z+w) + frame o p u B 0 = frame o p u B z + frame o p u B w := by
  have e : (fun i => (z+w) (.free i)) =
      (fun i => z (.free i)) + (fun i => w (.free i)) := rfl
  have e₀ : (fun i => (0 : Var I → ℤ) (.free i)) = 0 := rfl
  unfold frame
  rw [e,e₀,map_zero,map_add]
  simp only [Pi.add_apply,Pi.zero_apply,add_smul,zero_smul]
  abel

end Squares.One.Cubic
