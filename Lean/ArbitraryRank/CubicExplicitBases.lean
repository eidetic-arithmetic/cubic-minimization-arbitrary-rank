import CubicExplicitTwist
import CubicExplicitDictionary

/-! Use a biorthogonal family as a finite certificate of independence, valid in the number field and all its embeddings. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]


def Twin {L : Type} [Field L] (P Q : ι → ι → L) :=
  ∀ i j, P i ⬝ᵥ Q j = if i = j then 1 else 0

omit [NumberField K] in
theorem Twin.li {P Q : ι → ι → K} (h : Twin P Q) : LinearIndependent K P := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha j
  have he := congrArg (fun z => z ⬝ᵥ Q j) ha
  unfold Twin at h
  simp only [sum_dotProduct,smul_dotProduct,h,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,zero_dotProduct] at he
  exact he

theorem Twin.map {P Q : ι → ι → K} (h : Twin P Q) (σ : K ≃ₐ[ℚ] K) :
    Twin (fun i => σ ∘ P i) (fun i => σ ∘ Q i) := by
  intro i j
  have he := congrArg σ (h i j)
  simpa only [dotProduct,Function.comp_apply,map_sum,map_mul,apply_ite, map_one,map_zero] using he

theorem rel_dot {E : IntermediateField ℚ Galois.K} {a b : Space ι} {x y : ι → E}
    (ha : ∀ i, Galois.Rel (a i) (x i).val) (hb : ∀ i, Galois.Rel (b i) (y i).val) :
    Galois.Rel (a ⬝ᵥ b) (x ⬝ᵥ y).val := by
  change Galois.Rel _ (E.val (x ⬝ᵥ y))
  simp only [dotProduct,map_sum,map_mul]
  exact Galois.Corresponds.sum fun i _ => (ha i).mul (hb i)

theorem Twin.lift {E : IntermediateField ℚ Galois.K} {P Q : ι → Space ι} {L R : ι → ι → E}
    (h : Twin P Q)
    (hp : ∀ i j, Galois.Rel (P i j) (L i j).val) (hq : ∀ i j, Galois.Rel (Q i j) (R i j).val) :
    Twin L R := by
  intro i j
  have he := rel_dot (hp i) (hq j)
  rw [h] at he
  apply Subtype.ext
  split <;> rename_i e
  · rw [ite_eq_left e] at he
    exact he.right Galois.Corresponds.one
  rw [ite_eq_right e] at he
  exact he.zero_iff.mp rfl

#print axioms Twin.lift
#print axioms Twin.li
end CubicMin.Explicit
