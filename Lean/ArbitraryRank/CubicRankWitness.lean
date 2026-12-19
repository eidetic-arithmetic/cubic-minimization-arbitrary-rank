import CubicUnitSigns
import CubicCoordinates

/-! A finite algebraic witness of full logarithmic rank. Columns approximate a scalar matrix. No evaluation of a transcendental function is required to verify the witness. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

namespace Powers
open Hyperreal
variable {m : ℕ} {M : Fin m → Fin m → ℝ} {c : ℕ} {Z : Fin m → Fin m → ℤ}

def expTable (M : Fin m → Fin m → ℝ) (i j : Fin m) : ℝ* := ↑(Real.exp (M i j))

def axis (c : ℕ) (i k : Fin m) : ℝ := if k = i then (m+1:ℝ) * Real.log c else 0

def NearColumns (M : Fin m → Fin m → ℝ) (c : ℕ) (Z : Fin m → Fin m → ℤ) : Prop :=
  ∀ i k, |logMap M (fun j => ↑(Z i j)) k - axis c i k| ≤ Real.log c

theorem near_onto (hc : 1 < c) (h : NearColumns M c Z) : Function.Surjective (logMap M) := by
  have hL := Real.log_pos (show (1:ℝ) < c from by exact_mod_cast hc)
  let N := fun k i => logMap M (fun j => ↑(Z i j)) k
  have hn : Function.Surjective (logMap N) := by
    apply logMap_onto
    intro x k hk hx
    have ht : ∑ i, axis c i k * x i = (m+1:ℝ) * Real.log c * x k := by
      simp [axis,ite_mul]
    have hh : |logMap N x k - (m+1:ℝ) * Real.log c * x k| ≤ m * (Real.log c * x k) := by
      rw [logMap_apply,← ht,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
        (b := ∑ _i : Fin m, Real.log c * x k) ?_ (by simp))
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (h i k) (hx i) (abs_nonneg _) hL.le
    linarith only [(abs_le.mp hh).1,mul_pos hL hk]
  intro y
  obtain ⟨x,hx⟩ := hn y
  refine ⟨∑ i, x i • (fun j => (Z i j:ℝ)),?_⟩
  rw [map_sum,← hx]
  funext k
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,logMap_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem near_exists (ho : Function.Surjective (logMap M)) (hc : logBound M ≤ Real.log c) :
    ∃ Z, NearColumns M c Z := by
  choose x hx using fun i => ho (axis c i)
  refine ⟨fun i j => ⌊x i j⌋,fun i k => ?_⟩
  have h := round_error M (x i) k
  rw [hx] at h
  exact h.trans hc

def extent (X : Fin m → Fin m → ℝ*) : ℝ* :=
  ∏ i, ∏ j, if X i j < 1 then (X i j)⁻¹ else X i j

def target (c : ℕ) (i k : Fin m) : ℝ* := if k = i then (c:ℝ*)^(m+1) else 1

def power (X : Fin m → Fin m → ℝ*) (z : Fin m → ℤ) (k : Fin m) : ℝ* :=
  ∏ j, X k j ^ z j

def Rank (X : Fin m → Fin m → ℝ*) (c : ℕ) (Z : Fin m → Fin m → ℤ) : Prop :=
  1 < (c:ℝ*) ∧ extent X ≤ (c:ℝ*) ∧ ∀ i k,
    power X (Z i) k ≤ target c i k * c ∧ target c i k ≤ power X (Z i) k * c

theorem extent_exp (M : Fin m → Fin m → ℝ) :
    extent (expTable M) = coeRingHom (Real.exp (logBound M)) := by
  simp only [extent,logBound,Real.exp_sum,map_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  change (if (↑(Real.exp (M i j)) : ℝ*) < 1 then _ else _) = _
  by_cases h : M i j < 0
  · rw [ite_eq_left (by rw [← coe_one,coe_lt_coe];exact Real.exp_lt_one_iff.mpr h),
      abs_of_neg h,Real.exp_neg,map_inv₀]
    rfl
  rw [ite_eq_right (by rw [← coe_one,coe_lt_coe];exact mt Real.exp_lt_one_iff.mp h),
    abs_of_nonneg (le_of_not_gt h)]
  rfl

theorem target_exp (hc : 0 < c) (i k : Fin m) :
    target c i k = coeRingHom (Real.exp (axis c i k)) := by
  unfold target axis
  split
  · rw [← Nat.cast_add_one,Real.exp_nat_mul,Real.exp_log (by positivity : (0:ℝ) < c),
      map_pow,map_natCast]
  rw [Real.exp_zero,map_one]

theorem power_exp (M : Fin m → Fin m → ℝ) (z : Fin m → ℤ) (k : Fin m) :
    power (expTable M) z k = coeRingHom (Real.exp (logMap M (fun j => ↑(z j)) k)) := by
  have he (r : ℝ) (n : ℤ) : Real.exp (r * n) = Real.exp r ^ n := by
    have hp := zpow_pos (Real.exp_pos r) n
    rw [← Real.exp_log hp,Real.log_zpow,Real.log_exp,mul_comm]
  rw [power,logMap_apply,Real.exp_sum,map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [he,map_zpow₀];rfl

theorem interval (hc : 0 < c) (u v : ℝ) :
    (coeRingHom (Real.exp u) ≤ coeRingHom (Real.exp v) * c ∧
      coeRingHom (Real.exp v) ≤ coeRingHom (Real.exp u) * c) ↔ |u-v| ≤ Real.log c := by
  have hh : (c:ℝ*) = coeRingHom (Real.exp (Real.log c)) := by
    rw [Real.exp_log (by positivity : (0:ℝ) < c),map_natCast]
  rw [hh,← map_mul,← map_mul,← Real.exp_add,← Real.exp_add]
  change ((↑(Real.exp u) : ℝ*) ≤ ↑(Real.exp (v + Real.log c)) ∧
    (↑(Real.exp v) : ℝ*) ≤ ↑(Real.exp (u + Real.log c))) ↔ _
  rw [coe_le_coe,coe_le_coe,Real.exp_le_exp,Real.exp_le_exp,abs_le]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem rank_iff (hc : 1 < c) :
    Rank (expTable M) c Z ↔ Real.exp (logBound M) ≤ c ∧ NearColumns M c Z := by
  have h : (1:ℝ*) < c := by exact_mod_cast hc
  have h' : extent (expTable M) ≤ (c:ℝ*) ↔ Real.exp (logBound M) ≤ c := by
    rw [extent_exp,← map_natCast coeRingHom c]
    exact coe_le_coe
  have h0 := Nat.zero_lt_of_lt hc
  simp only [Rank,h,true_and,h',power_exp,target_exp h0,interval h0,NearColumns]

theorem rank_exists (ho : Function.Surjective (logMap M)) :
    ∃ c Z, Rank (expTable M) c Z := by
  obtain ⟨c,hc⟩ := exists_nat_gt (max 1 (Real.exp (logBound M)))
  have h : 1 < c := by exact_mod_cast ((le_max_left _ _).trans_lt hc)
  have h' := ((le_max_right _ _).trans_lt hc).le
  have hl := Real.log_le_log (Real.exp_pos _) h'
  rw [Real.log_exp] at hl
  obtain ⟨Z,hZ⟩ := near_exists ho hl
  exact ⟨c,Z,(rank_iff h).mpr ⟨h',hZ⟩⟩

theorem Rank.onto (h : Rank (expTable M) c Z) : Function.Surjective (logMap M) := by
  have hc : 1 < c := by exact_mod_cast h.1
  exact near_onto hc ((rank_iff hc).mp h).2

end Powers

#print axioms Powers.Rank.onto
#print axioms Powers.rank_exists
end CubicMin.Machine
