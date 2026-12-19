import CubicLogReal
import CubicLogSlot
import CubicLogConjugate

/-! Each algebraic conjugation gives a rational row operation on
the matrix of real logarithms. Its entries are 0, −1, 2, since the
two conjugate places have equal weight. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois.Layout
variable {ι β : Type} [Fintype β] {L : Layout ι β} {Z : β → Scalars β}

def mixer (L : Layout ι β) (g : G) : Op β :=
  realOp fun k i => (L.wt g i k 0 : ℝ)

theorem mixer_rat (L : Layout ι β) (g : G) : RatMap (L.mixer g) := by
  intro x hx k
  rw [Elim.expand]
  refine RatVal.sum fun i _ => (hx i).mul ?_
  rw [Elim.entry,mixer,realOp_unit,map_intCast]
  exact Zed.rat ⟨_,rfl⟩

theorem mixer_real (L : Layout ι β) (g : G) (x : β → ℝ) (k) :
    L.mixer g (realVec x) k = realH (L.row g x k) := by
  rw [mixer,realOp_apply]
  rfl

def leading (Z : β → Scalars β) : β × β → K := fun p => Z p.2 p.1 0

def matrix (Z : β → Scalars β) : Op β := realOp fun k i => logSq (Z i) k

theorem matrix_entry (Z : β → Scalars β) :
    mat (matrix Z) = (2:ℝ*) • readings (leading Z) := by
  funext p
  rw [mat,matrix,realOp_unit,logSq,map_add,Pi.smul_apply,smul_eq_mul,two_mul]
  rfl

theorem mixed (h : ∀ i, L.NormOne (Z i)) (g : G) :
    mat ((L.mixer g).comp (matrix Z)) =
      (2:ℝ*) • ((2:ℝ*) • readings ((g⁻¹ : G) ∘ leading Z)) := by
  funext p
  have hu : matrix Z (unitV p.2) = (2:ℝ*) • realVec (fun k => lg (Z p.2 k 0)) := by
    funext k
    rw [matrix,realOp_unit,logSq,map_add,Pi.smul_apply,smul_eq_mul,two_mul]
    rfl
  rw [mat,LinearMap.comp_apply,hu,map_smul,Pi.smul_apply,Pi.smul_apply,
    mixer_real,(h p.2).conjugate g,map_mul,map_ofNat,Pi.smul_apply]
  rfl

theorem preserves (h : ∀ i, L.NormOne (Z i)) (hn : ∀ i k j, Z i k j ≠ 0) (g : G) :
    PreservesRows (matrix Z) (L.mixer g) := by
  refine ⟨L.mixer_rat g,?_⟩
  rw [mixed h,matrix_entry]
  have hz : ∀ i, leading Z i ≠ 0 := fun _ => hn _ _ _
  have hr : ∀ i, cc (leading Z i) = leading Z i := fun i => (h _).real _
  apply in_hull.mpr
  intro l hl he
  rw [map_smul,smul_eq_mul] at he
  have hh := in_hull.mp (reading_hull hz hr g⁻¹) hl
    ((mul_eq_zero.mp he).resolve_left two_ne_zero)
  rw [map_smul,map_smul,hh,smul_zero,smul_zero]

#print axioms preserves
end CubicMin.Galois.Layout
