import CubicSchmidtHeight

/-! Pass algebraic linear maps to ordinary real matrices. The output
index may be a different finite type than the input index. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
open Hyperreal ArchimedeanClass
variable {ι κ : Type} [Fintype ι] [Fintype κ] {P : MapV ι κ}

def matrix (e : ι ≃ κ) (P : MapV ι κ) (i j : ι) : ℝ :=
  stdPart (P (unitV j) (e i))

omit [Fintype κ] in
theorem real_matrix (e : ι ≃ κ) (hp : AlgMap P) (i j : ι) :
    coeRingHom (matrix e P i j) = P (unitV j) (e i) := (hp (unitV_alg j) (e i)).std

omit [Fintype κ] in
theorem matrix_alg (e : ι ≃ κ) (hp : AlgMap P) (i j : ι) :
    IsAlgebraic ℚ (matrix e P i j) := by
  apply Galois.pull_alg Galois.realH
  change IsAlgebraic ℚ (coeRingHom (matrix e P i j))
  rw [real_matrix e hp]
  exact (hp (unitV_alg j) (e i)).algebraic

theorem matrix_ind (e : ι ≃ κ) (hp : AlgMap P) (ho : Function.Surjective P) :
    LinearIndependent ℝ (matrix e P) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g h
  have hh (j) : ∑ i, coeRingHom (g i) * P (unitV j) (e i) = 0 := by
    have he := congrArg coeRingHom (congrFun h j)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_mul,
      map_zero,real_matrix e hp] using he
  let f : Form κ := ∑ i, coeRingHom (g i) • coord (e i)
  have hf (v) : f (P v) = 0 := by
    rw [← unitV_sum v,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hz : f (P (unitV j)) = 0 := by
      simpa only [f,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,coord_apply] using hh j
    rw [map_smul,map_smul,hz,smul_zero]
  intro j
  obtain ⟨v,hv⟩ := ho (unitV (e j))
  have he := hf v
  rw [hv] at he
  apply coeRingHom.injective
  simpa [f,LinearMap.sum_apply,unitV_eq] using he

omit [Fintype κ] in
theorem eval_real (e : ι ≃ κ) (hp : AlgMap P) (v : ι → ℤ) (i : ι) :
    coeRingHom (∑ j, matrix e P i j * (v j : ℝ)) = P (zvec v) (e i) := by
  rw [map_sum,← unitV_sum (zvec v),map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,real_matrix e hp,map_intCast,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem prod_real (e : ι ≃ κ) (hp : AlgMap P) (v : ι → ℤ) :
    coeRingHom (∏ i, |∑ j, matrix e P i j * (v j : ℝ)|) = |∏ i, P (zvec v) i| := by
  rw [map_prod,← e.prod_comp (P (zvec v)),Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_abs,eval_real e hp]

theorem identify (h : Function.Bijective P) : Nonempty (ι ≃ κ) := by
  have he := (LinearEquiv.ofBijective P h).finrank_eq
  rw [Module.finrank_pi,Module.finrank_pi] at he
  exact ⟨Fintype.equivOfCardEq he⟩

#print axioms matrix_ind
end CubicMin.Pivot
