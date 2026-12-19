import CubicExplicitIndex
import CubicExplicitPrimitive

/-! A computable upper bound for the discriminant from a bounded set of integral generators. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K]


theorem det_control {n m B : ℕ} (hn : n ≤ m) (x : Fin n → ℂ)
    (h : ∀ i, ‖x i‖ ≤ B) :
    ‖(Matrix.vandermonde x).det‖ ≤ (((2*B+1:ℕ)^m)^m : ℕ) := by
  let b := 2*(B:ℝ)+1
  have hb : 1 ≤ b := by unfold b; simp
  have hh (i : Fin n) : ∏ j ∈ Finset.Ioi i, ‖x j - x i‖ ≤ b^m := by
    have hs : (Finset.Ioi i).card ≤ m :=
      (Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans hn)
    refine le_trans ?_ (pow_le_pow_right₀ hb hs)
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    exact (norm_sub_le ..).trans ((add_le_add (h j) (h i)).trans (by unfold b;linarith))
  rw [Matrix.det_vandermonde]
  simp only [norm_prod,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  refine (Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (fun i _ => hh i)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_right₀ (one_le_pow₀ hb) hn

def discrBound (d B : ℕ) := (((2*B+1)^d)^d)^2

theorem discr_bound {d B : ℕ} (hd : finrank ℚ K ≤ d) {z : K} (hi : IsIntegral ℤ z)
    (hb : ∀ σ : Emb K, ‖σ z‖ ≤ B) (he : Function.Injective (fun σ : Emb K => σ z)) :
    Data K (d + discrBound d B) := by
  let e := (Fintype.equivFinOfCardEq (AlgHom.card ℚ K ℂ)).symm
  let V := Matrix.vandermonde (fun i => e i z)
  obtain ⟨a,ha⟩ := power_index e hi
  change V.det^2 = _ at ha
  have hn : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (he.comp e.injective)
  have hna : a ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at ha
    exact (pow_ne_zero _ hn) ha
  have he' := congrArg norm ha
  rw [norm_pow,norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_intCast] at he'
  have hp : (1:ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs hna
  refine ⟨hd.trans (Nat.le_add_right ..),(Real.log_le_self (abs_nonneg _)).trans ?_⟩
  refine (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (n := 2) hp)).trans ?_
  rw [← he',Nat.cast_add]
  apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
  rw [discrBound,Nat.cast_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (det_control hd _ (fun i => hb (e i))) _

def fieldBound (d m B : ℕ) := d + discrBound d (m*d^2*B)

theorem field_bound {ι : Type} [Fintype ι] {d B m : ℕ} (hd : finrank ℚ K ≤ d)
    (hc : card ι ≤ m) (x : ι → K) (hi : ∀ i, IsIntegral ℤ (x i))
    (hb : ∀ i (σ : Emb K), ‖σ (x i)‖ ≤ B)
    (he : ∀ σ τ : Emb K, (∀ i, σ (x i) = τ (x i)) → σ = τ) :
    Data K (fieldBound d m B) := by
  obtain ⟨_,hz,hz',hinj⟩ := small_primitive hd hc x hi hb he
  exact discr_bound hd hz hz' hinj

#print axioms field_bound
end CubicMin.Explicit
