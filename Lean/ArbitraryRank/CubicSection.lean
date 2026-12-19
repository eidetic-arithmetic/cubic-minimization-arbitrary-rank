import CubicAlgebraic

/-! Linear sections over the coefficient field. Applying a linear
retraction coefficientwise respects equations over that field. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

variable {ι κ : Type} {P : MapV ι κ}

theorem MapV.section_exists (P : MapV ι κ) :
    ∃ Q : MapV κ ι, ∀ x, P (Q (P x)) = P x := by
  obtain ⟨g,hg⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  obtain ⟨Q,hQ⟩ := g.exists_extend
  refine ⟨Q,fun x => ?_⟩
  have h1 : Q (P x) = g (P.rangeRestrict x) := DFunLike.congr_fun hQ (P.rangeRestrict x)
  rw [h1]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (P.rangeRestrict x))

theorem StdMap.section_exists [Fintype ι] [Fintype κ] (h : StdMap P) :
    ∃ Q : MapV κ ι, StdMap Q ∧ ∀ x, P (Q (P x)) = P x := by
  obtain ⟨Q,hQ⟩ := MapV.section_exists P
  obtain ⟨π⟩ := has_retraction
  have he : (P.comp (π.project Q)).comp P = P := by
    apply MapV.ext_std
    intro x hx
    rw [LinearMap.comp_apply,LinearMap.comp_apply,π.project_apply Q (h hx),← π.map h,hQ]
    exact π.fixed (h hx)
  exact ⟨_,π.project_real Q,fun x => DFunLike.congr_fun he x⟩

structure AlgRet where
  val : ℝ* →+ ℝ*
  alg : ∀ x, Alg (val x)
  hom : ∀ ⦃a⦄, Alg a → ∀ x, val (a*x) = a * val x
  one : val 1 = 1

theorem has_algRet : Nonempty AlgRet := by
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one algField (one_ne_zero : (1 : ℝ*) ≠ 0)
  refine ⟨algField.subtype.toAddMonoidHom.comp g.toAddMonoidHom,
    fun x => (g x).property,?_,?_⟩
  · intro a ha x
    let b : algField := ⟨a,ha⟩
    change (↑(g (b • x)) : ℝ*) = a * ↑(g x)
    rw [map_smul,smul_eq_mul,Subfield.coe_mul]
  · change (↑(g 1) : ℝ*) = 1
    rw [hg]
    rfl

namespace AlgRet
variable (π : AlgRet) {x : Space ι}

def vec (x : Space ι) : Space ι := fun j => π.val (x j)
theorem algV (x : Space ι) : AlgV (π.vec x) := fun _ => π.alg _
theorem fixed (hx : AlgV x) : π.vec x = x := by
  funext i
  simpa [vec,π.one] using π.hom (hx i) 1

variable [Fintype ι]
theorem form {l : Form ι} (hl : AlgL l) (x : Space ι) :
    π.val (l x) = l (π.vec x) := by
  rw [Form.expand l x,map_sum,Form.expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (x i),π.hom (hl (unitV_alg i)),mul_comm]
  rfl

theorem map (hp : AlgMap P) (x : Space ι) :
    π.vec (P x) = P (π.vec x) := funext fun j => π.form (hp.row j) x

def project (P : MapV ι κ) : MapV ι κ := lin (π.vec (mat P))
theorem project_alg (P : MapV ι κ) : AlgMap (π.project P) := by
  intro x hx i
  rw [project,lin_apply]
  exact Alg.sum fun j _ => (hx j).mul (π.alg _)

theorem project_apply (P : MapV ι κ) (hx : AlgV x) :
    π.project P x = π.vec (P x) := by
  funext i
  change _ = π.val (P x i)
  rw [project,lin_apply,Elim.expand,map_sum]
  exact Finset.sum_congr rfl fun j _ => (π.hom (hx j) _).symm

end AlgRet

theorem AlgMap.section_exists [Fintype ι] [Fintype κ] (h : AlgMap P) :
    ∃ Q : MapV κ ι, AlgMap Q ∧ ∀ x, P (Q (P x)) = P x := by
  obtain ⟨Q,hQ⟩ := MapV.section_exists P
  obtain ⟨π⟩ := has_algRet
  have he : (P.comp (π.project Q)).comp P = P := by
    apply MapV.ext_units
    intro i
    have hx := h (unitV_alg i)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,π.project_apply Q hx,← π.map h,hQ]
    exact π.fixed hx
  exact ⟨_,π.project_alg Q,fun x => DFunLike.congr_fun he x⟩

#print axioms AlgMap.section_exists
end CubicMin
