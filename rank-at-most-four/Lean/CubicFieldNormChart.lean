import CubicLatticeConjugation
import TernaryUnitSearch

/-! Uniform unit descent in a real/complex embedding chart of a cubic field. -/
namespace CubicFieldNormChart
open NumberField CubicPolyhedra TernaryUnitDescent TernarySlices IntegerLineOptimizer
open IntegralUnitPeriod CubicFieldUnit
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

noncomputable def obs {F : Type*} [Field F] [Algebra ℝ F] (e : Basis (Fin 3) ℤ (𝓞 K)) (φ : K →+* F)
    (x : Fin 3 → ℝ) : F := ∑ i,algebraMap ℝ F (x i)*φ ((e i:𝓞 K):K)

theorem column {F : Type*} [Field F] (e : Basis (Fin 3) ℤ (𝓞 K)) (φ : K →+* F)
    (u : (𝓞 K)ˣ) (j : Fin 3) :
    (∑ i,((unitMatrix e u : Mat 3) i j:F)*φ ((e i:𝓞 K):K))=φ (u:K)*φ ((e j:𝓞 K):K) := by
  let z := (u:𝓞 K)*e j
  have he (i) : (unitMatrix e u : Mat 3) i j=e.repr z i := Algebra.leftMulMatrix_eq_repr_mul .. 
  simp only [he]
  have h := congrArg (fun t : 𝓞 K => φ (t:K)) (e.sum_repr z)
  simpa [z,map_sum,zsmul_eq_mul] using h

theorem action {F : Type*} [Field F] [Algebra ℝ F] (e : Basis (Fin 3) ℤ (𝓞 K)) (φ : K →+* F)
    (u : (𝓞 K)ˣ) (x : Fin 3 → ℝ) :
    obs e φ (realImage (unitMatrix e u) x)=φ (u:K)*obs e φ x := by
  simp only [obs,realImage,map_sum,map_mul,map_intCast,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  calc
    _ = (algebraMap ℝ F) (x j) * ∑ i,((unitMatrix e u : Mat 3) i j:F)*φ ((e i:𝓞 K):K) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ = _ := by rw [column]; ring

theorem obs_smul {F : Type*} [Field F] [Algebra ℝ F] (e : Basis (Fin 3) ℤ (𝓞 K)) (φ : K →+* F)
    (a : ℝ) (x : Fin 3 → ℝ) : obs e φ (a • x)=algebraMap ℝ F a*obs e φ x := by
  simp only [obs,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intros; ring

noncomputable def weight (e : Basis (Fin 3) ℤ (𝓞 K)) (σ : K →+* ℝ) (A : Mat 3) (j : Fin 3) :=
  ∑ i,(A i j:ℝ)*σ ((e i:𝓞 K):K)

theorem real_weights (e : Basis (Fin 3) ℤ (𝓞 K)) (σ : K →+* ℝ) (A : Mat 3) (x : Fin 3 → ℝ) :
    obs e σ (realImage A x)=∑ j,x j*weight e σ A j := by
  change (∑ i,(∑ j,(A i j:ℝ)*x j)*σ ((e i:𝓞 K):K))=_
  simp only [Finset.sum_mul,weight,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _; ring

theorem real_smul (A : Mat 3) (r : ℝ) (x : Fin 3 → ℝ) : realImage A (r • x)=r • realImage A x := by
  funext i; simp only [realImage,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

/-- An embedding chart gives the norm on the original lattice and its two
archimedean factors on real directions. The axis lies in the open orthant. -/
structure Chart (K : Type*) [Field K] [NumberField K] (f : Objective 3) where
  degree : Module.finrank ℚ K=3
  basis : Basis (Fin 3) ℤ (𝓞 K)
  realPlace : K →+* ℝ
  complexPlace : K →+* ℂ
  lattice : Mat 3
  fullRank : lattice.det≠0
  origin : Point 3
  scale : ℚ
  scale_pos : 0<scale
  constant : ℚ
  value : ∀ x,evaluate f x=scale*Algebra.norm ℚ
    ((basis.equivFun.symm (lattice.mulVec x+origin):𝓞 K):K)+constant
  leading : ∀ x,TernaryLeading.form f x=(scale:ℝ)*obs basis realPlace (realImage lattice x)*
    Complex.normSq (obs basis complexPlace (realImage lattice x))
  separates : Function.Injective (fun x => (obs basis realPlace (realImage lattice x),obs basis complexPlace (realImage lattice x)))
  positive : ∀ i,0<weight basis realPlace lattice i
  interior : ∀ x : Fin 3 → ℝ,(∀ i,0≤x i) → x≠0 → obs basis complexPlace (realImage lattice x)=0 → ∀ i,0<x i

theorem axis_action (f : Objective 3) (c : Chart K f) :
    ∃ (B : Rows) (s : Point 3) (a : ℝ),0<a ∧ a<1 ∧
      (∀ x,evaluate f (image B s x)=evaluate f x) ∧
      ∀ x : Fin 3 → ℝ,(∀ i,0≤x i) → x≠0 → TernaryLeading.form f x≤0 →
        realImage B x=a • x ∧ ∀ i,0<x i := by
  let e := c.basis
  let σ := c.realPlace
  let τ := c.complexPlace
  let A := c.lattice
  obtain ⟨u,J,hp,hlt,hn,hM⟩ := CubicLatticeConjugation.lattice_unit σ c.degree e A c.fullRank
  let M : Mat 3 := (unitMatrix e u:Mat 3)
  let B := CubicLatticeConjugation.linear A J
  let s := CubicLatticeConjugation.shift A J c.origin
  have hlin : A*B=M*A := by rw [show M=1+A.det • J from hM]; exact CubicLatticeConjugation.commutes A J
  have hr (x : Fin 3 → ℝ) : realImage A (realImage B x)=realImage M (realImage A x) := by
    rw [← CubicLatticeConjugation.real_mult,hlin,CubicLatticeConjugation.real_mult]
  refine ⟨B,s,σ (u:K),hp,hlt,?_,?_⟩
  · intro x
    rw [c.value,c.value]
    have hvec : image B s x=B.mulVec x+s := by funext i; exact add_comm .. 
    have he : A.mulVec (image B s x)+c.origin=M.mulVec (A.mulVec x+c.origin) := by
      rw [hvec,show M=1+A.det • J from hM]; exact CubicLatticeConjugation.affine_eq A J c.origin x
    change _*Algebra.norm ℚ ((e.equivFun.symm (A.mulVec (image B s x)+c.origin):𝓞 K):K)+_=_ 
    rw [he,norm_invariant e u hn]
  · intro x hx hne hz
    have hex : ∃ i,x i≠0 := by by_contra! h; exact hne (funext h)
    obtain ⟨i,hi⟩ := hex
    have px : 0<obs e σ (realImage A x) := by
      rw [real_weights]
      apply Finset.sum_pos' (fun j _ => mul_nonneg (hx j) (c.positive j).le)
      exact ⟨i,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (hx i) hi.symm) (c.positive i)⟩
    have pos : 0<(c.scale:ℝ)*obs e σ (realImage A x) := mul_pos (by exact_mod_cast c.scale_pos) px
    rw [c.leading] at hz
    have hnorm : Complex.normSq (obs e τ (realImage A x))=0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hz pos) (Complex.normSq_nonneg _)
    have haxis := Complex.normSq_eq_zero.mp hnorm
    have heig : realImage B x=σ (u:K) • x := by
      apply c.separates
      apply Prod.ext
      · change obs e σ (realImage A (realImage B x))=obs e σ (realImage A (σ (u:K) • x))
        rw [hr,real_smul,action,obs_smul]; rfl
      · change obs e τ (realImage A (realImage B x))=obs e τ (realImage A (σ (u:K) • x))
        rw [hr,real_smul,action,obs_smul,haxis,mul_zero,mul_zero]
    exact ⟨heig,c.interior x hx hne haxis⟩

theorem has_symmetry (f : Objective 3) (c : Chart K f) : TernaryUnitSearch.hasSymmetry f := by
  obtain ⟨B,s,a,hp,hlt,hi,heig⟩ := axis_action f c
  refine ⟨B,s,TernaryUnitSearch.invariant_of_values f B s hi,?_⟩
  intro x hx hn hz
  obtain ⟨he,hx'⟩ := heig x hx hn hz
  rw [he]
  constructor
  · exact fun i => mul_pos hp (hx' i)
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact mul_lt_of_lt_one_left (Finset.sum_pos (fun i _ => hx' i) Finset.univ_nonempty) hlt

def solve (f : Objective 3) (h : Nonempty (Chart K f)) : Answer (Point 3) :=
  TernaryUnitSearch.solve f (h.elim (has_symmetry f))

theorem solve_correct (f : Objective 3) (h : Nonempty (Chart K f)) :
    Correct (evaluate f) nonneg (solve f h) := TernaryUnitSearch.solve_correct .. 
end CubicFieldNormChart
