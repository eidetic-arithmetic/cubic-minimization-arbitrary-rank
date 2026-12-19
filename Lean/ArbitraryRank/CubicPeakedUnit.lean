import CubicSlotField
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-! One Dirichlet unit with a prescribed distinguished place, made
congruent to one at a prescribed nonzero integer. Its logarithms on
embeddings sum to zero and are strictly negative away from the
distinguished embedding and its complex conjugate. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open NumberField
variable {D : Type} [Field D] [NumberField D] {n : ℤ}

def lg (a : K) : ℝ := Real.log ‖embed a‖

theorem lg_unit (u : (𝓞 D)ˣ) : ∑ σ : Emb D, lg (σ (u : D)) = 0 := by
  have h : ∀ σ : Emb D, ‖embed (σ (u : D))‖ ≠ 0 :=
    fun σ => norm_ne_zero_iff.mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr
      (NumberField.Units.coe_ne_zero u)))
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  unfold lg
  rw [← Real.log_prod (fun σ _ => h σ),← norm_prod,← map_prod,
    ← Algebra.norm_eq_prod_embeddings ℚ K,AlgHom.commutes]
  rcases (abs_eq zero_le_one).mp (NumberField.Units.norm D u) with he|he <;> simp [he]

theorem pow_one_mod (hn : n ≠ 0) (u : (𝓞 D)ˣ) :
    ∃ m : ℕ, 0 < m ∧ (n : 𝓞 D) ∣ (((u^m : (𝓞 D)ˣ) : 𝓞 D) - 1) := by
  let I : Ideal (𝓞 D) := Ideal.span {(n : 𝓞 D)}
  have hi : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Int.cast_ne_zero.mpr hn)
  have := Ideal.finiteQuotientOfFreeOfNeBot I hi
  let f := Ideal.Quotient.mk I
  obtain ⟨m,hm,he⟩ := (u.isUnit.map f).isOfFinOrder.exists_pow_eq_one
  refine ⟨m,hm,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq (I := I) |>.mp ?_)⟩
  rw [_root_.Units.val_pow_eq_pow_val,map_pow,map_one]
  exact he

theorem unit_congr (u : (𝓞 D)ˣ) (h : (n : 𝓞 D) ∣ ((u : 𝓞 D) - 1)) (σ : Emb D) :
    Congruent n (σ (u : D)) ∧ Congruent n (σ (u : D))⁻¹ := by
  obtain ⟨y,hy⟩ := h
  have hi (x : 𝓞 D) : IsIntegral ℤ (σ (x : D)) := IsIntegral.map σ x.isIntegral_coe
  have he : σ (u : D) - 1 = n * σ (y : D) := by
    have hh := congrArg σ (congrArg (algebraMap (𝓞 D) D) hy)
    simp only [map_sub,map_mul,map_one,map_intCast] at hh
    exact hh
  have hu : (σ (u : D))⁻¹ = σ ((u⁻¹ : (𝓞 D)ˣ) : D) := by
    rw [← zpow_neg_one,← map_zpow₀,← NumberField.Units.coe_zpow u,zpow_neg_one]
  refine ⟨⟨_,hi y,he⟩,⟨-(σ (u : D))⁻¹ * σ (y : D),?_,?_⟩⟩
  · rw [hu]
    exact (hi _).neg.mul (hi y)
  · have hn : σ (u : D) ≠ 0 := (map_ne_zero _).mpr (NumberField.Units.coe_ne_zero u)
    linear_combination -(σ (u : D))⁻¹ * he + inv_mul_cancel₀ hn

structure Peak (a : Emb D) (n : ℤ) (u : D) : Prop where
  ne : u ≠ 0
  cong : ∀ σ : Emb D, Congruent n (σ u) ∧ Congruent n (σ u)⁻¹
  sum : ∑ σ : Emb D, lg (σ u) = 0
  neg : ∀ σ : Emb D, σ ≠ a → σ ≠ post cc a → lg (σ u) < 0

theorem peak (a : Emb D) (hn : n ≠ 0) : ∃ u, Peak a n u := by
  let place := fun σ : Emb D => InfinitePlace.mk (embed.comp σ).toRingHom
  obtain ⟨v,hv⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit D (place a)
  obtain ⟨m,hm,he⟩ := pow_one_mod hn v
  refine ⟨((v^m : (𝓞 D)ˣ) : D),NumberField.Units.coe_ne_zero _,unit_congr _ he,lg_unit _,?_⟩
  intro σ h1 h2
  have hp : place σ ≠ place a := by
    intro hh
    rcases InfinitePlace.mk_eq_iff.mp hh.symm with h|h
    · exact h1 (AlgHom.ext fun x => emb_inj (RingHom.congr_fun h x).symm)
    · exact h2 (AlgHom.ext fun x => emb_inj (RingHom.congr_fun h x).symm)
  unfold lg
  rw [NumberField.Units.coe_pow,map_pow,map_pow,norm_pow,Real.log_pow]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast hm) (hv _ hp)

#print axioms peak
end CubicMin.Galois
