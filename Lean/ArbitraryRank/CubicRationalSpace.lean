import CubicRationalHull

/-! Rational subspaces in the working field. The coefficient
functionals in a field basis extract rational vectors, and each
vector is a finite linear combination of its extractions. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Module
variable {ι : Type} {x y : Space ι} {U V : Submodule ℝ* (Space ι)}

def RatSpace (V : Submodule ℝ* (Space ι)) : Prop :=
  ∀ ⦃x⦄, x ∈ V → ∀ φ : Dual ℚ ℝ*, extract φ x ∈ V

theorem extract_smul (φ : Dual ℚ ℝ*) (c : ℝ*) (hx : RatV x) :
    extract φ (c • x) = (φ c : ℝ*) • x := by
  funext i
  obtain ⟨q,hq⟩ := hx i
  rw [extract,Pi.smul_apply,smul_eq_mul,hq,mul_comm,← Rat.smul_def,map_smul,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,Rat.cast_mul,mul_comm,hq]

theorem extract_add (φ : Dual ℚ ℝ*) (x y : Space ι) :
    extract φ (x+y) = extract φ x + extract φ y := by
  funext i
  simp only [extract,Pi.add_apply,map_add,Rat.cast_add]

theorem RatSpace.top : RatSpace (⊤ : Submodule ℝ* (Space ι)) := fun _ _ _ => trivial

theorem RatSpace.bot : RatSpace (⊥ : Submodule ℝ* (Space ι)) := by
  intro x hx φ
  rw [show x = 0 from hx]
  change extract φ (0 : Space ι) = 0
  funext i
  simp [extract]

theorem RatSpace.sup (hu : RatSpace U) (hv : RatSpace V) : RatSpace (U ⊔ V) := by
  intro x hx φ
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hu ha φ,_,hv hb φ,(extract_add ..).symm⟩

theorem RatSpace.span (s : Set (Space ι)) (h : ∀ x ∈ s, RatV x) :
    RatSpace (Submodule.span ℝ* s) := by
  intro x hx
  suffices ∀ c : ℝ*, ∀ φ, extract φ (c • x) ∈ Submodule.span ℝ* s by
    simpa using this 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    intro c φ
    rw [extract_smul _ _ (h y hy)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hy)
  | zero =>
    intro c φ
    have he : extract φ (0 : Space ι) = 0 := by funext i;simp [extract]
    rw [smul_zero,he]
    exact Submodule.zero_mem _
  | add x y _ _ ih jh =>
    intro c φ
    rw [smul_add,extract_add]
    exact Submodule.add_mem _ (ih c φ) (jh c φ)
  | smul a x _ ih =>
    intro c φ
    rw [smul_smul]
    exact ih _ _

variable [Fintype ι]

theorem RatSpace.hull (x : Space ι) : RatSpace (CubicMin.hull x) := by
  intro y hy φ
  refine in_hull.mpr fun l hl he => ?_
  rw [hl.extract,in_hull.mp hy hl he,map_zero,Rat.cast_zero]

theorem of_extract (h : ∀ φ, extract φ x ∈ V) : x ∈ V := by
  classical
  let b := Basis.ofVectorSpace ℚ ℝ*
  let s := Finset.univ.biUnion fun i => (b.repr (x i)).support
  have he : x = ∑ j ∈ s, b j • extract (b.coord j) x := by
    funext i
    have hs : (b.repr (x i)).support ⊆ s := Finset.subset_biUnion_of_mem
      (fun j => (b.repr (x j)).support) (Finset.mem_univ i)
    have hh := b.linearCombination_repr (x i)
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ hs (fun j a => a • b j)
      (fun j _ => zero_smul _ _)] at hh
    rw [Finset.sum_apply]
    refine hh.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Pi.smul_apply,smul_eq_mul,extract,Basis.coord_apply,Rat.smul_def,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => V.smul_mem _ (h _)

theorem RatSpace.induction (hu : RatSpace U)
    (h : ∀ x ∈ U, RatV x → x ∈ V) : U ≤ V :=
  fun x hx => of_extract fun φ => h _ (hu hx φ) (extract_rat φ x)

#print axioms RatSpace.induction
end CubicMin
