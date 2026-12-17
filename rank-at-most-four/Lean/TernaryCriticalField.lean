import CubicFieldQuadraticJet
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! Recover a real cubic number field from a singular ternary direction
before assuming a norm representation. -/
namespace TernaryCriticalField
open CubicPolyhedra TernaryRationalZero TernaryAffineDescent CubicFieldQuadraticJet

noncomputable def observation (d : Fin 3 → ℝ) : Weights →ₗ[ℚ] ℝ where
  toFun w := linearR w d
  map_add' u v := by simp [linearR,add_mul,Finset.sum_add_distrib]
  map_smul' a u := by simp [linearR,Algebra.smul_def,Finset.mul_sum,mul_assoc]

def products (u v : Weights) : QForm := ∑ i,∑ j,(u i*v j) • pair i j

theorem products_eval (d : Fin 3 → ℝ) (u v : Weights) :
    value d (products u v)=linearR u d*linearR v d := by
  rw [products,map_sum]
  simp only [map_sum,map_smul,pair_value]
  change (∑ i,∑ j,((u i*v j:ℚ):ℝ)*(d i*d j))=_
  simp [linearR,Fin.sum_univ_three]; ring

/-- The rational span of the normalized coordinates is a field. The input
hypotheses are a singular derivative, no rational radical, and rational
linear independence of the direction coordinates. -/
theorem recover (g : Objective 3) (d : Fin 3 → ℝ) (h₀ : d 0=1)
    (indep : ∀ w : Weights,linearR w d=0 → w=0)
    (singular : ∀ v,derivH g d (ratVec v)=0) (radical : Function.Injective (jet g)) :
    ∃ F : IntermediateField ℚ ℝ,Module.finrank ℚ F=3 ∧
      ∀ z : ℝ,z∈F ↔ ∃ w : Weights,linearR w d=z := by
  let L := observation d
  have hi : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr indep)
  have hone : ∃ w : Weights,linearR w d=1 := by
    refine ⟨![1,0,0],?_⟩
    simp [linearR,Fin.sum_univ_three,h₀]
  have mulclosed {a b : ℝ} (ha : a∈LinearMap.range L) (hb : b∈LinearMap.range L) : a*b∈LinearMap.range L := by
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    obtain ⟨j,w,h⟩ := decompose_at g d (by rw [h₀]; norm_num) indep
      (fun z => (jet_value ..).trans (singular z)) radical (products u v)
    refine ⟨w,?_⟩
    have he := congrArg (value d) h
    rw [map_add,jet_value,singular,zero_add,complement_value,h₀,one_mul,products_eval] at he
    exact he
  let S : Subalgebra ℚ ℝ :=
    { __ := LinearMap.range L
      mul_mem' := mulclosed
      one_mem' := hone
      algebraMap_mem' := fun t => by
        obtain ⟨w,hw⟩ := hone
        refine ⟨t • w,?_⟩
        rw [map_smul,show L w=1 from hw]; simp [Algebra.smul_def] }
  let e : Weights ≃ₗ[ℚ] S := LinearEquiv.ofInjective L hi
  letI : FiniteDimensional ℚ S := e.finiteDimensional
  let F := Algebra.IsAlgebraic.toIntermediateField S
  refine ⟨F,?_,fun _ => Iff.rfl⟩
  change Module.finrank ℚ S=3
  rw [← e.finrank_eq]; simp [Weights]

end TernaryCriticalField
