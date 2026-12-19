import CubicExplicitBound

/-! Separate complex embeddings by an integral linear combination with coefficients from a grid of size one more than the square of the degree. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K]


abbrev Emb (K : Type) [Field K] [NumberField K] := K →ₐ[ℚ] ℂ

theorem avoid (x y : K) :
    ∃ j : ℕ, j ≤ (finrank ℚ K)^2 ∧ ∀ σ τ : Emb K,
      σ (x+j*y) = τ (x+j*y) → σ x = τ x ∧ σ y = τ y := by
  by_contra! hn
  let I := Fin ((finrank ℚ K)^2+1)
  have hb (i : I) : ∃ p : Emb K × Emb K,
      p.1 (x+i.val*y) = p.2 (x+i.val*y) ∧ (p.1 x = p.2 x → p.1 y ≠ p.2 y) := by
    obtain ⟨σ,τ,h,e⟩ := hn i.val (Nat.le_of_lt_succ i.isLt)
    exact ⟨(σ,τ),h,e⟩
  choose p hp hq using hb
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by
    rw [Fintype.card_prod,AlgHom.card];simp [I,pow_two])
  have hi := hp i
  have hj := hp j
  rw [he] at hi
  simp only [map_add,map_mul,map_natCast] at hi hj
  have hne : (i.val : ℂ) ≠ j.val := Nat.cast_injective.ne (Fin.val_injective.ne hij)
  have hs : (p j).1 y = (p j).2 y := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((i.val : ℂ) - j.val)*((p j).1 y - (p j).2 y) = 0 by
      linear_combination hi - hj)).resolve_left
    exact sub_ne_zero.mpr hne
  rw [hs] at hj
  exact hq j (add_right_cancel hj) hs

theorem separate_set {ι : Type} {d B : ℕ} (hd : finrank ℚ K ≤ d) (x : ι → K)
    (hi : ∀ i, IsIntegral ℤ (x i)) (hb : ∀ i (σ : Emb K), ‖σ (x i)‖ ≤ B)
    (s : Finset ι) :
    ∃ z : K, IsIntegral ℤ z ∧ (∀ σ : Emb K, ‖σ z‖ ≤ (s.card:ℝ)*d^2*B) ∧
      ∀ σ τ : Emb K, σ z = τ z → ∀ i ∈ s, σ (x i) = τ (x i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,isIntegral_zero,by simp,by simp⟩
  | insert i s h ih =>
    obtain ⟨z,hz,hb',he⟩ := ih
    obtain ⟨j,hj,ha⟩ := avoid z (x i)
    refine ⟨z+j*x i,hz.add ((isIntegral_natCast _).mul (hi _)),?_,?_⟩
    · intro σ
      rw [map_add,map_mul,map_natCast,Finset.card_insert_of_notMem h]
      apply (norm_add_le ..).trans
      rw [norm_mul,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
      have hj' : (j:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hj.trans (Nat.pow_le_pow_left hd 2)
      have ht := mul_le_mul hj' (hb i σ) (norm_nonneg _) (sq_nonneg _)
      linarith only [hb' σ,ht]
    intro σ τ e k hk
    obtain ⟨h₁,h₂⟩ := ha σ τ e
    rcases Finset.mem_insert.mp hk with rfl|hm
    · exact h₂
    exact he σ τ h₁ _ hm

theorem small_primitive {ι : Type} [Fintype ι] {d B m : ℕ} (hd : finrank ℚ K ≤ d)
    (hc : card ι ≤ m) (x : ι → K) (hi : ∀ i, IsIntegral ℤ (x i))
    (hb : ∀ i (σ : Emb K), ‖σ (x i)‖ ≤ B)
    (he : ∀ σ τ : Emb K, (∀ i, σ (x i) = τ (x i)) → σ = τ) :
    ∃ z : K, IsIntegral ℤ z ∧ (∀ σ : Emb K, ‖σ z‖ ≤ ((m*d^2*B:ℕ):ℝ)) ∧
      Function.Injective (fun σ : Emb K => σ z) := by
  obtain ⟨z,hz,hs,ha⟩ := separate_set hd x hi hb Finset.univ
  refine ⟨z,hz,fun σ => (hs σ).trans ?_,fun {σ τ} h => he σ τ fun i => ha σ τ h i (Finset.mem_univ _)⟩
  rw [Finset.card_univ]
  push_cast
  gcongr

#print axioms small_primitive
end CubicMin.Explicit
