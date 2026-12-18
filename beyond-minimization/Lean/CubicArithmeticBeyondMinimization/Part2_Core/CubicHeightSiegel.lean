import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightSize
import Mathlib.Combinatorics.Pigeonhole

/-! A counting lemma for simultaneous integer equations of controlled height. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem box_kernel (A : κ → ι → ℤ) {u : ℕ} (hu : 1 < u) (ha : Fintype.card ι ≤ u)
    (hA : ∀ j i, |A j i| ≤ (u:ℤ)) (hk : 5*Fintype.card κ < Fintype.card ι) :
    ∃ c : ι → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |c i| < (u:ℤ)) ∧
      ∀ j, ∑ i, c i * A j i = 0 := by
  classical
  let T (x : ι → Fin u) (j : κ) : ℤ := ∑ i, ((x i).val:ℤ)*A j i
  have ht (x : ι → Fin u) (j : κ) : |T x j| ≤ (u:ℤ)^3 := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _i : ι, (u:ℤ)*u := Finset.sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ (x i).val)]
        exact mul_le_mul (by exact_mod_cast (x i).isLt.le) (hA j i) (abs_nonneg _) (by positivity)
      _ ≤ (u:ℤ)^3 := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        have h : (Fintype.card ι:ℤ) ≤ u := by exact_mod_cast ha
        linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (u:ℤ))]
  have h₂ : 2*u^3 < u^5 := by
    have h : 2 < u^2 := by nlinarith
    rw [show u^5 = u^2*u^3 by ring]
    exact Nat.mul_lt_mul_of_pos_right h (by positivity)
  let f (x : ι → Fin u) (j : κ) : Fin (u^5) :=
    ⟨(T x j+(u:ℤ)^3).toNat, by
      have h := abs_le.mp (ht x j)
      have h' : 2*(u:ℤ)^3 < ((u^5:ℕ):ℤ) := by exact_mod_cast h₂
      omega⟩
  have hcard : Fintype.card (κ → Fin (u^5)) < Fintype.card (ι → Fin u) := by
    simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul]
    exact pow_lt_pow_right₀ hu hk
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨fun i => ((x i).val:ℤ)-(y i).val, ?_,?_,?_⟩
  · by_contra! hzero
    apply hne
    ext i
    have h0 := hzero i
    omega
  · intro i
    change |((x i).val:ℤ)-(y i).val| < (u:ℤ)
    rw [abs_lt]
    have ha' := (x i).isLt
    have hb' := (y i).isLt
    omega
  · intro j
    have hk' := congrArg Fin.val (congrFun he j)
    simp only [f] at hk'
    have h1 := abs_le.mp (ht x j)
    have h2 := abs_le.mp (ht y j)
    have hT : T x j = T y j := by omega
    simp only [sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hT

theorem small_kernel (A : κ → ι → ℤ) {H : ℝ} (hH : 1 ≤ H)
    (ha : (Fintype.card ι:ℝ) ≤ exp H) (hA : ∀ j i, |(A j i:ℝ)| ≤ exp H)
    (hk : 5*Fintype.card κ < Fintype.card ι) :
    ∃ c : ι → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |(c i:ℝ)| ≤ exp H) ∧
      ∀ j, ∑ i, c i * A j i = 0 := by
  let u := ⌈exp H⌉₊
  have he : exp H ≤ (u:ℝ) := Nat.le_ceil _
  have hu : 1 < u := by
    exact_mod_cast (show (1:ℝ) < u by linarith [add_one_le_exp H])
  have hu' : Fintype.card ι ≤ u := by exact_mod_cast ha.trans he
  obtain ⟨c,hc,hb,hd⟩ := box_kernel A hu hu'
    (fun j i => by exact_mod_cast (hA j i).trans he) hk
  refine ⟨c,hc,fun i => ?_,hd⟩
  have h : |(c i:ℝ)| + 1 ≤ u := by
    exact_mod_cast (show |c i| + 1 ≤ (u:ℤ) by have := hb i; omega)
  have h' : (u:ℝ) < exp H + 1 := Nat.ceil_lt_add_one (exp_pos H).le
  linarith

end CubicMin.Height
