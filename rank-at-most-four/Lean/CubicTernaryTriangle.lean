import CubicHyperplaneConjugacy
import CubicEssentialContact
namespace CubicTernaryTriangle
open CubicPolyhedra CubicIntegerJets CubicSingularJoins CubicEssentialContact CubicRadicalKernel
open CubicSurfaceField CubicCriticalQuartic CubicPenaltyLimit CubicDeformedBox
open CubicIntegralChart CubicExactCriticalChart CubicSecondOrder CubicGeometricJets
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem polar_of_invariant (f : Objective n) (v : Vec n K)
    (inv : ∀ x : Vec n K,∀ t : K,cubic f castQ (x+t • v)=cubic f castQ x) (x : Vec n K) : polar f castQ x v=0 := by
  have h (t : K) : t*polar f castQ x v+t^2*polar f castQ v x+t^3*cubic f castQ v=0 := by
    have e := inv x t; change cubic f castQ (fun i => x i+t*v i)=_ at e
    rw [expansion] at e; linear_combination e
  linear_combination h 1 - (1/3)*h (-1) - (1/6)*h 2

theorem coordinates (g : Input 3) (core : Core g S) :
    ∃ E : Vec 3 ℂ ≃ₗ[ℂ] Vec 3 ℂ,∀ x,cubic (objective g) castQ x=E x 0*E x 1*E x 2 := by
  obtain ⟨L,M,N,prod⟩ := CubicHyperplaneConjugacy.geometric_product (objective g) core.2.2.2.1 (core.2.2.2.2.1 rfl)
  let E : Vec 3 ℂ →ₗ[ℂ] Vec 3 ℂ := LinearMap.pi ![L,M,N]
  have rep (x) : cubic (objective g) castQ x=E x 0*E x 1*E x 2 := prod x
  have inj : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro v z; by_contra nz
    have pl (x) : polar (objective g) castQ x v=0 := polar_of_invariant _ _ (fun y t => by rw [rep,rep]; simp [z]) x
    obtain ⟨u,ne,h⟩ := CubicGeometricRadical.descend (objective g) v nz pl
    obtain ⟨w,wn,wk,_⟩ := CubicBoundedRadical.short_vector (objective g) ⟨u,ne,h⟩
    exact core.2.1 ⟨w,wn,wk⟩
  let e := LinearEquiv.ofBijective E ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  exact ⟨e,rep⟩

def axis (i : Fin 3) : Vec 3 K := fun j => if j=i then 1 else 0

theorem singular_products (f : Objective 3) (E : Vec 3 K ≃ₗ[K] Vec 3 K)
    (rep : ∀ x,cubic f castQ x=E x 0*E x 1*E x 2) (x : Vec 3 K) (sg : singular f x) :
    ∀ i j : Fin 3,i≠j → E x i * E x j=0 := by
  have dif (r : Fin 3) :
      polar f castQ x (E.symm (axis r))=axis r 0*E x 1*E x 2 + E x 0*axis r 1*E x 2 + E x 0*E x 1*axis r 2 := by
    let v := E.symm (axis r)
    have formula (t : K) := expansion f castQ x v t
    have h (t : K) : (E x 0+t*axis r 0)*(E x 1+t*axis r 1)*(E x 2+t*axis r 2)=
        cubic f castQ x+t*polar f castQ x v+t^2*polar f castQ v x+t^3*cubic f castQ v := by
      have e := formula t; change cubic f castQ (x+t • v)=_ at e
      rw [rep (x+t • v),map_add,map_smul] at e
      simpa only [v,LinearEquiv.apply_symm_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using e
    rw [rep x] at h
    linear_combination -h 1+(1/3)*h (-1)+(1/6)*h 2
  have zero (r) := (dif r).symm.trans (sg _)
  intro i j ne
  have h0 := zero 0; have h1 := zero 1; have h2 := zero 2
  have e0 : E x 1*E x 2=0 := by simpa [axis] using h0
  have e1 : E x 0*E x 2=0 := by simpa [axis] using h1
  have e2 : E x 0*E x 1=0 := by simpa [axis] using h2
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact e0 | exact e1 | exact e2 | exact (mul_comm ..).trans e0 | exact (mul_comm ..).trans e1 | exact (mul_comm ..).trans e2

theorem normalized (f : Objective 3) (E : Vec 3 K ≃ₗ[K] Vec 3 K)
    (rep : ∀ x,cubic f castQ x=E x 0*E x 1*E x 2) (x : Vec 3 K) (sg : singular f x) (j : Fin 3) (one : x j=1) :
    ∃ r : Fin 3,x=((E.symm (axis r)) j)⁻¹ • E.symm (axis r) := by
  obtain ⟨r,nz⟩ : ∃ i,E x i≠0 := by
    by_contra! no
    have eq : E x=0 := funext no
    have z : x=0 := E.injective (by simpa using eq)
    exact one_ne_zero (one.symm.trans (congrFun z j))
  have only (i : Fin 3) (ne : i≠r) : E x i=0 :=
    (mul_eq_zero.mp (singular_products f E rep x sg r i (Ne.symm ne))).resolve_left nz
  have eq : x=E x r • E.symm (axis r) := by
    apply E.injective; rw [map_smul,LinearEquiv.apply_symm_apply]
    funext i; by_cases ne : i=r
    · simp [axis,ne]
    · simp [axis,ne,only i ne]
  have atj := congrFun eq j
  change x j=E x r*(E.symm (axis r)) j at atj
  rw [one] at atj
  have k : (E.symm (axis r)) j≠0 := fun h => one_ne_zero (atj.trans (by rw [h,mul_zero]))
  have v : E x r=((E.symm (axis r)) j)⁻¹ := by apply mul_right_cancel₀ k; rw [inv_mul_cancel₀ k]; exact atj.symm
  exact ⟨r,eq.trans (by rw [v])⟩

theorem finite (g : Input 3) (core : Core g S) (j : Fin 3) : (locus (test g j)).Finite := by
  obtain ⟨E,f⟩ := coordinates g core
  let pts (r : Fin 3) := ((E.symm (axis r)) j)⁻¹ • E.symm (axis r)
  let incl (x : V 3) := Complex.ofRealHom ∘ x
  have inj : Function.Injective incl := fun _ _ e => funext fun i => Complex.ofReal_injective (congrFun e i)
  apply ((Set.finite_range pts).preimage inj.injOn).subset
  intro x hx
  have co := core.1.2.2.2.2.1
  have cop : copositive (objective g) := fun u h => (CubicGeometricJets.leading g u) ▸ co u h
  obtain ⟨sg,one⟩ := CubicQuaternaryContactField.singular_at g j cop x hx
  obtain ⟨r,eq⟩ := normalized _ E f (incl x) ((map_singular _ _ _).mpr sg) j (by simp [incl,one])
  exact ⟨r,eq.symm⟩
end CubicTernaryTriangle
