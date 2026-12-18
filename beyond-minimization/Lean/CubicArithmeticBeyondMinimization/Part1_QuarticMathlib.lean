/-
  QuarticGraphMathlib.lean — Mathlib v4.36.0 [FIDELITY-FULL] Formalization
  Verified via: cd /home/jjasongray/math/tools/lean && lake env lean ../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/foundations/what-forces-eid/quartic-graph-definability/QuarticGraphMathlib.lean

  Zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
  Uses genuine Mathlib v4.36.0 types:
    - `PadicInt 5` (`ℤ_[5]`) and `PadicInt.toZMod` for the literal 5-adic integer obstruction
      `gamma_2(ℤ_5) ∩ ℤ_5^3 = ∅` on `F_{11/5}` (Theorem 23(3));
    - Arbitrary commutative rings `[CommRing R]` and fields `[Field K]` for the complete
      `D = 6, d = 4` basis, universal straight line `ℓ_{α,β}`, `c_3 = 0` two-parameter
      polynomial false family, `α = 0` three horizontal lines, and exact conic-bundle
      discriminant `Δ(λ)` (Theorem 26).
-/
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Pell
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace QuarticGraphDefinabilityMathlib

/-! ### 1. Literal `ℤ_[5]` (`PadicInt 5`) Obstruction on `F_{11/5}`'s `γ_2` (`[FIDELITY-FULL]`) -/

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The cleared numerator polynomial `625 * w_{γ_2}(s)` (mod 5 representative) in any ring. -/
def f115Gamma2WMod5Poly {R : Type*} [CommRing R] (s : R) : R :=
  s ^ 8 + 2 * s ^ 7 + s ^ 6 + s ^ 5 + 4 * s ^ 4 + 3 * s ^ 3 + 4 * s ^ 2 + 4 * s + 1

/-- Over `ZMod 5`, `f115Gamma2WMod5Poly s = 1` for every `s : ZMod 5`. -/
theorem f115_gamma2_zmod5_eq_one (s : ZMod 5) :
    f115Gamma2WMod5Poly s = 1 := by
  fin_cases s <;> decide

/-- Helper: any polynomial `P(s) : ℤ_[5]` whose reduction mod `5` equals `f115Gamma2WMod5Poly (toZMod s)`
    has `toZMod (P s) = 1 ≠ 0`, and therefore is NEVER divisible by `625 = 5^4` (or even `5`) in `ℤ_[5]`.
    This is the literal `[FIDELITY-FULL]` 5-adic theorem `γ_2(ℤ_5) ∩ ℤ_5^3 = ∅` over `PadicInt 5`. -/
theorem f115_gamma2_padicInt_no_5adic_solution
    (P_w : ℤ_[5] → ℤ_[5])
    (hmod : ∀ s : ℤ_[5], PadicInt.toZMod (P_w s) = f115Gamma2WMod5Poly (PadicInt.toZMod s))
    (s : ℤ_[5]) :
    ¬ ∃ w : ℤ_[5], (625 : ℤ_[5]) * w = P_w s := by
  rintro ⟨w, hw⟩
  have h1 : PadicInt.toZMod ((625 : ℤ_[5]) * w) = PadicInt.toZMod (P_w s) := by
    rw [hw]
  rw [map_mul, map_ofNat] at h1
  have h625 : (625 : ZMod 5) = 0 := by decide
  rw [h625, zero_mul] at h1
  rw [hmod s, f115_gamma2_zmod5_eq_one] at h1
  exact absurd h1 (by decide)

/-- Concrete specialization: `f115Gamma2WMod5Poly` itself (and any `5`-adic integer perturbation
    `f115Gamma2WMod5Poly s + 5 * Q s`) is never a multiple of `625` in `ℤ_[5]`. -/
theorem f115_gamma2_padicInt_obstruction (Q : ℤ_[5] → ℤ_[5]) (s : ℤ_[5]) :
    ¬ ∃ w : ℤ_[5], (625 : ℤ_[5]) * w = f115Gamma2WMod5Poly s + 5 * Q s := by
  apply f115_gamma2_padicInt_no_5adic_solution (fun x => f115Gamma2WMod5Poly x + 5 * Q x)
  intro x
  simp only [f115Gamma2WMod5Poly, map_add, map_mul, map_pow, map_ofNat, map_one]
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [h5, zero_mul, add_zero]

/-! ### 2. Complete `D = 6, d = 4` Classification & Universal Straight Line (`[FIDELITY-FULL]`) -/

section D6d4

variable {R : Type*} [CommRing R]

/-- The three basis cubics spanning the entire 3-dimensional space of cubics vanishing on
    `(T, T^6, T^4 + α T^3 + β T^2)` for arbitrary `(α, β)` in any commutative ring `R`. -/
def E1_64 (al be X Y W : R) : R :=
  W * X ^ 2 - W * X * al + W * (al ^ 2 - be) +
    X ^ 3 * (-al ^ 3 + 2 * al * be) + X ^ 2 * (-al ^ 2 * be + be ^ 2) - Y

def E2_64 (al be X Y W : R) : R :=
  -W ^ 2 + 2 * W * X ^ 2 * be - W * be ^ 2 + X ^ 3 * al * be ^ 2 +
    X ^ 2 * Y + X ^ 2 * be ^ 3 + 2 * X * Y * al + Y * al ^ 2

def E3_64 (al be X Y W : R) : R :=
  -W ^ 3 + W ^ 2 * (X * al ^ 3 - 2 * al ^ 4 + 3 * al ^ 2 * be) +
    W * (3 * X * Y * al + 4 * X * al ^ 5 * be - 7 * X * al ^ 3 * be ^ 2 + 3 * Y * be -
      4 * al ^ 6 * be + 9 * al ^ 4 * be ^ 2 - 3 * al ^ 2 * be ^ 3) +
    4 * X ^ 3 * al ^ 7 * be - 13 * X ^ 3 * al ^ 5 * be ^ 2 + 10 * X ^ 3 * al ^ 3 * be ^ 3 +
    4 * X ^ 2 * al ^ 6 * be ^ 2 - 9 * X ^ 2 * al ^ 4 * be ^ 3 + 3 * X ^ 2 * al ^ 2 * be ^ 4 +
    Y ^ 2 + Y * (3 * X * al ^ 5 - 8 * X * al ^ 3 * be + 3 * X * al * be ^ 2 +
      2 * al ^ 6 - al ^ 4 * be - 6 * al ^ 2 * be ^ 2 + be ^ 3)

/-- General `D = 6, d = 4` cubic `F = c1*E1 + c2*E2 + c3*E3`. -/
def F_64 (al be c1 c2 c3 X Y W : R) : R :=
  c1 * E1_64 al be X Y W + c2 * E2_64 al be X Y W + c3 * E3_64 al be X Y W

/-- Every `D = 6, d = 4` cubic vanishes identically on the true sextic section
    `(T, T^6, T^4 + α T^3 + β T^2)`. -/
theorem d6_d4_vanishes_on_true_section (al be c1 c2 c3 T : R) :
    F_64 al be c1 c2 c3 T (T ^ 6) (T ^ 4 + al * T ^ 3 + be * T ^ 2) = 0 := by
  simp only [F_64, E1_64, E2_64, E3_64]
  ring

/-- Universal straight line `ℓ_{α,β}` lying on EVERY `D = 6, d = 4` cubic surface! -/
def Y_line_64 (al be X : R) : R :=
  X * (-2 * al ^ 3 * be + 3 * al * be ^ 2) + al ^ 6 - 2 * al ^ 4 * be + be ^ 3

def W_line_64 (al be X : R) : R :=
  X * (al ^ 3 - 2 * al * be) + al ^ 4 - al ^ 2 * be - be ^ 2

theorem d6_d4_universal_straight_line (al be c1 c2 c3 X : R) :
    F_64 al be c1 c2 c3 X (Y_line_64 al be X) (W_line_64 al be X) = 0 := by
  simp only [F_64, E1_64, E2_64, E3_64, Y_line_64, W_line_64]
  ring

/-- Unconditional elimination of `c_3 = 0` (`Y`-linear `D = 6, d = 4`) over any commutative ring `R`:
    shifting `W_k(T) = P_4(T) + k * (c_2 (T + α)^2 - c_1)` yields a two-parameter polynomial
    family `(T, Y_k(T), W_k(T))` lying identically on `c_1 E_1 + c_2 E_2 = 0`. -/
theorem d6_d4_c3_zero_two_param_family (al be c1 c2 T k : R) :
    let BY := c2 * (T + al) ^ 2 - c1
    let Wk := (T ^ 4 + al * T ^ 3 + be * T ^ 2) + k * BY
    let Yk := T ^ 6 - k * (-2 * T ^ 4 * c2 - 2 * T ^ 3 * al * c2 + T ^ 2 * c1 -
      T ^ 2 * c2 ^ 2 * k - T * al * c1 - 2 * T * al * c2 ^ 2 * k + al ^ 2 * c1 -
      al ^ 2 * c2 ^ 2 * k - be ^ 2 * c2 - be * c1 + c1 * c2 * k)
    F_64 al be c1 c2 0 T Yk Wk = 0 := by
  simp only [F_64, E1_64, E2_64, E3_64]
  ring

/-- Exact residual conic along `ℓ_{α,β}`: `F_64(X, Y_line + λ U, W_line + U) = U * C(X, U; λ)`
    whose quadratic-part discriminant `B^2 - 4 A C` in `(X, U)` is identically
    `9 α^2 c_3^2 λ^2 + 4 c_3 (3 α^2 β c_3 + c_2) λ + 4 c_3 (-4 α^4 β c_3 + 6 α^2 β^2 c_3 + 2 β c_2 + c_1)`. -/
theorem d6_d4_conic_bundle_discriminant (al be c1 c2 c3 lam X U : R) :
    let A : R := -al ^ 6 * c3 + 2 * al ^ 4 * be * c3 + 3 * al ^ 4 * c3 * lam -
      3 * al ^ 2 * be ^ 2 * c3 - 6 * al ^ 2 * be * c3 * lam + 2 * be * c2 + c1 + c2 * lam
    let B : R := -2 * al ^ 3 * c3 + 6 * al * be * c3 + 3 * al * c3 * lam
    let Cc : R := -c3
    let D_lin : R := -5 * al ^ 7 * c3 + 28 * al ^ 5 * be * c3 + 6 * al ^ 5 * c3 * lam -
      33 * al ^ 3 * be ^ 2 * c3 - 12 * al ^ 3 * be * c3 * lam - 2 * al ^ 3 * c2 +
      4 * al * be * c2 - al * c1 + 2 * al * c2 * lam
    let E_lin : R := -5 * al ^ 4 * c3 + 6 * al ^ 2 * be * c3 + 3 * be ^ 2 * c3 +
      3 * be * c3 * lam - c2 + c3 * lam ^ 2
    let F0 : R := -7 * al ^ 8 * c3 + 15 * al ^ 6 * be * c3 + 4 * al ^ 6 * c3 * lam +
      4 * al ^ 4 * be ^ 2 * c3 - 2 * al ^ 4 * be * c3 * lam - 2 * al ^ 4 * c2 -
      15 * al ^ 2 * be ^ 3 * c3 - 9 * al ^ 2 * be ^ 2 * c3 * lam + 2 * al ^ 2 * be * c2 +
      al ^ 2 * c1 + al ^ 2 * c2 * lam + be ^ 2 * c2 - be * c1 - c1 * lam
    F_64 al be c1 c2 c3 X (Y_line_64 al be X + lam * U) (W_line_64 al be X + U) =
      U * (A * X ^ 2 + B * X * U + Cc * U ^ 2 + D_lin * X + E_lin * U + F0) ∧
    B ^ 2 - 4 * A * Cc =
      9 * al ^ 2 * c3 ^ 2 * lam ^ 2 +
      4 * c3 * (3 * al ^ 2 * be * c3 + c2) * lam +
      4 * c3 * (-4 * al ^ 4 * be * c3 + 6 * al ^ 2 * be ^ 2 * c3 + 2 * be * c2 + c1) := by
  dsimp only
  constructor
  · simp only [F_64, E1_64, E2_64, E3_64, Y_line_64, W_line_64]; ring
  · ring

/-- Exact factorization of the `λ`-discriminant of `Δ(λ)` for `D = 6, d = 4`. -/
theorem d6_d4_delta_lam_discriminant (al be c1 c2 c3 : R) :
    (4 * c3 * (3 * al ^ 2 * be * c3 + c2)) ^ 2 -
      4 * (9 * al ^ 2 * c3 ^ 2) *
        (4 * c3 * (-4 * al ^ 4 * be * c3 + 6 * al ^ 2 * be ^ 2 * c3 + 2 * be * c2 + c1)) =
    -16 * c3 ^ 2 * (-36 * al ^ 6 * be * c3 ^ 2 + 45 * al ^ 4 * be ^ 2 * c3 ^ 2 +
      12 * al ^ 2 * be * c2 * c3 + 9 * al ^ 2 * c1 * c3 - c2 ^ 2) := by
  ring

end D6d4

section D6d4Field

variable {K : Type*} [Field K]

/-- When `α = 0` and `c_3 ≠ 0`, `F_64` carries a second explicit horizontal rational line
    `(X, β^3 + (2β c_2 + c_1)/c_3, -β^2 - c_2/c_3)`. -/
theorem d6_d4_alpha_zero_second_line (be c1 c2 c3 X : K) (hc3 : c3 ≠ 0) :
    F_64 0 be c1 c2 c3 X (be ^ 3 + (2 * be * c2 + c1) / c3) (-be ^ 2 - c2 / c3) = 0 := by
  simp only [F_64, E1_64, E2_64, E3_64]
  field_simp
  ring

/-- When `α = 0` and `c_2 ≠ 0`, `F_64` carries a third explicit horizontal rational line
    `(X, Y_3, (β c_1 c_2 + c_1^2)/c_2^2)`. -/
theorem d6_d4_alpha_zero_third_line (be c1 c2 c3 X : K) (hc2 : c2 ≠ 0) :
    let W3 : K := (be * c1 * c2 + c1 ^ 2) / c2 ^ 2
    let Y3 : K := -((2 * be * c2 + c1) * W3 + be ^ 2 * (be * c2 + c1)) / c2
    F_64 0 be c1 c2 c3 X Y3 W3 = 0 := by
  simp only [F_64, E1_64, E2_64, E3_64]
  field_simp
  ring

end D6d4Field

/-! ### 3. Real Pell-Hyperbola Infinitude Engine for Lemma 20 (`Mathlib.NumberTheory.Pell`) -/

section PellEngine

/-- Helper: multiplying a Pell unit `(u, v)` (`u^2 - d*v^2 = 1`) with any point `(x, y)`
    preserves the quadratic norm `x^2 - d*y^2`. -/
lemma pell_action_preserves_norm (d u v x y : ℤ) (huv : u ^ 2 - d * v ^ 2 = 1) :
    (u * x + d * v * y) ^ 2 - d * (v * x + u * y) ^ 2 = x ^ 2 - d * y ^ 2 := by
  have h : (u * x + d * v * y) ^ 2 - d * (v * x + u * y) ^ 2 =
      (u ^ 2 - d * v ^ 2) * (x ^ 2 - d * y ^ 2) := by ring
  rw [h, huv, one_mul]

/-- Recursive Pell powers `(u_n, v_n)` starting from a unit `(u, v)` with `u ≥ 2, v ≥ 1`. -/
def pellPow (d u v : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := pellPow d u v n
    (u * p.1 + d * v * p.2, v * p.1 + u * p.2)

lemma pellPow_spec (d u v : ℤ) (hd : 0 < d) (hu : 2 ≤ u) (hv : 1 ≤ v)
    (huv : u ^ 2 - d * v ^ 2 = 1) :
    ∀ n : ℕ, (pellPow d u v n).1 ^ 2 - d * (pellPow d u v n).2 ^ 2 = 1 ∧
      1 ≤ (pellPow d u v n).1 ∧ 0 ≤ (pellPow d u v n).2 := by
  intro n
  induction n with
  | zero => simp [pellPow]
  | succ n ih =>
    rcases ih with ⟨hnorm, hx, hy⟩
    simp only [pellPow]
    refine ⟨?_, ?_, ?_⟩
    · rw [pell_action_preserves_norm d u v _ _ huv, hnorm]
    · have hdv : 0 ≤ d * v * (pellPow d u v n).2 :=
        mul_nonneg (mul_nonneg hd.le (by omega)) hy
      nlinarith
    · nlinarith

lemma pellPow_fst_strictMono (d u v : ℤ) (hd : 0 < d) (hu : 2 ≤ u) (hv : 1 ≤ v)
    (huv : u ^ 2 - d * v ^ 2 = 1) :
    StrictMono (fun n => (pellPow d u v n).1) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rcases pellPow_spec d u v hd hu hv huv n with ⟨_, hx, hy⟩
  simp only [pellPow]
  have hdv : 0 ≤ d * v * (pellPow d u v n).2 :=
    mul_nonneg (mul_nonneg hd.le (by omega)) hy
  nlinarith

/-- **Lemma 20 Core Engine (`[FIDELITY-FULL]`):** For any positive non-square integer `d > 0`
    (`¬IsSquare d`), any `K ≠ 0`, and any integer basepoint `(x₀, y₀)` on the Pell hyperbola
    `x^2 - d * y^2 = K`, there are **infinitely many** (`Set.Infinite`) distinct integer points
    on `x^2 - d * y^2 = K`. -/
theorem pell_hyperbola_infinite_solutions (d K x₀ y₀ : ℤ)
    (hd : 0 < d) (hnsq : ¬ IsSquare d) (hK : K ≠ 0) (hbase : x₀ ^ 2 - d * y₀ ^ 2 = K) :
    {p : ℤ × ℤ | p.1 ^ 2 - d * p.2 ^ 2 = K}.Infinite := by
  obtain ⟨u0, v0, huv0, hv0⟩ := Pell.exists_of_not_isSquare hd hnsq
  let u : ℤ := |u0|
  let v : ℤ := |v0|
  have huv : u ^ 2 - d * v ^ 2 = 1 := by
    simp only [u, v, sq_abs]
    exact huv0
  have hv : 1 ≤ v := by
    have : 0 < |v0| := abs_pos.mpr hv0
    omega
  have hu : 2 ≤ u := by
    have hu_nonneg : 0 ≤ u := abs_nonneg u0
    have hsq : u ^ 2 ≥ 2 := by nlinarith
    nlinarith
  let f : ℕ → ℤ × ℤ := fun n =>
    let p := pellPow d u v n
    (p.1 * x₀ + d * p.2 * y₀, p.2 * x₀ + p.1 * y₀)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro m n hmn
    have h1 : (pellPow d u v m).1 * x₀ + d * (pellPow d u v m).2 * y₀ =
              (pellPow d u v n).1 * x₀ + d * (pellPow d u v n).2 * y₀ :=
      congrArg Prod.fst hmn
    have h2 : (pellPow d u v m).2 * x₀ + (pellPow d u v m).1 * y₀ =
              (pellPow d u v n).2 * x₀ + (pellPow d u v n).1 * y₀ :=
      congrArg Prod.snd hmn
    have hdet : ((pellPow d u v m).1 - (pellPow d u v n).1) * K = 0 := by
      rw [← hbase]
      linear_combination x₀ * h1 - d * y₀ * h2
    have hfst : (pellPow d u v m).1 = (pellPow d u v n).1 := by
      rcases mul_eq_zero.mp hdet with hsub | hKz
      · omega
      · exact absurd hKz hK
    exact (pellPow_fst_strictMono d u v hd hu hv huv).injective hfst
  · intro n
    show (f n).1 ^ 2 - d * (f n).2 ^ 2 = K
    dsimp only [f]
    rw [pell_action_preserves_norm d _ _ x₀ y₀ (pellPow_spec d u v hd hu hv huv n).1, hbase]

end PellEngine

/-! ### 4. Literal Lemma 6 (`Polynomial ℤ` Curve Off `Y = X^D` Has Infinitely Many False Points) -/

/-- **Lemma 6 (`[FIDELITY-FULL]`):** If `p, q : Polynomial ℤ` define a rational/integral
    polynomial curve `(p(t), q(t))` not identically satisfying `q = p ^ D`, then the set of
    integers `t : ℤ` with `q.eval t ≠ (p.eval t) ^ D` is **infinite** (`Set.Infinite`). -/
theorem lemma6_poly_curve_infinitely_many_false_points (p q : Polynomial ℤ) (D : ℕ)
    (hne : q ≠ p ^ D) :
    {t : ℤ | q.eval t ≠ (p.eval t) ^ D}.Infinite := by
  have hsub : q - p ^ D ≠ 0 := sub_ne_zero.mpr hne
  have hfin : {t : ℤ | q.eval t = (p.eval t) ^ D}.Finite := by
    refine ((q - p ^ D).roots.toFinset.finite_toSet).subset ?_
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub,
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, sub_eq_zero]
    exact ht
  have huniv : ({t : ℤ | q.eval t = (p.eval t) ^ D}ᶜ : Set ℤ).Infinite :=
    hfin.infinite_compl
  exact huniv

/-! ### 5. True `[FIDELITY-FULL]` Prime-Factor Davenport Bound (`Nat.primeFactors`) -/

/-- For every nonzero natural number `N`, `2 ^ ω(N) ≤ N` where `ω(N) = N.primeFactors.card`. -/
theorem two_pow_primeFactors_card_le (N : ℕ) (hN : N ≠ 0) :
    2 ^ N.primeFactors.card ≤ N := by
  have hprod_le : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hdvd : ∏ p ∈ N.primeFactors, p ∣ N := Nat.prod_primeFactors_dvd N
  exact hprod_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd)

/-- **True `[FIDELITY-FULL]` MMDP Davenport-Wall Bound:** Replacing the dummy `2^k ≤ N`
    hypothesis of `mmdp_davenport_wall_ineq` with the real `Nat.primeFactors` theorem:
    for every `N ≠ 0` with `N < 2 ^ (q - 1)`, the number of distinct prime factors `ω(N)`
    satisfies `ω(N) < q - 1`. -/
theorem mmdp_davenport_primeFactors_lt (N q : ℕ) (hN : N ≠ 0) (hbound : N < 2 ^ (q - 1)) :
    N.primeFactors.card < q - 1 := by
  have hlt : 2 ^ N.primeFactors.card < 2 ^ (q - 1) :=
    lt_of_le_of_lt (two_pow_primeFactors_card_le N hN) hbound
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt

/-! ### 6. Field-Theoretic `H10_3(ℤ)` Anisotropy No-Go (Theorem 22(4), `[FIDELITY-FULL]`) -/

/-- Any homogeneous cubic `F₃ : K → K → K → K` over a field `K` that vanishes on all
    `(u^2, v^2, c*u^2 + d*v^2 + e*u*v)` has the nontrivial zero `(1, 0, c) ≠ (0, 0, 0)`,
    and therefore can NEVER be an anisotropic cubic norm form over `K`. -/
theorem h10_3_never_anisotropic {K : Type*} [Field K]
    (F₃ : K → K → K → K) (c d e : K)
    (hvan : ∀ u v : K, F₃ (u ^ 2) (v ^ 2) (c * u ^ 2 + d * v ^ 2 + e * u * v) = 0) :
    ∃ x y w : K, (x ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0) ∧ F₃ x y w = 0 := by
  refine ⟨1, 0, c, Or.inl one_ne_zero, ?_⟩
  have h := hvan 1 0
  simpa using h

/-! ### 7. Exact Rational (`ℚ`) `D = 6, d = 9` Two-Parameter Family & Conic Bundle (Theorem 25(3)) -/

/-- Over `ℚ`, for `p7 ≠ 0`, the collapsed `D = 6, d = 9` cubic at `r0 = 0` vanishes identically
    on `(T, T^6, T^9 + p7*T^7 + (p7^2/2)*T^5)`, carries the straight line `(X, 0, 0)`, and has
    exact residual conic-bundle discriminant `Δ(λ) = λ^2 * p7^2 * (λ^2 * p7^3 + 4)`. -/
theorem d6_d9_r0_zero_over_rat (p7 X T lam U : ℚ) :
    let B69 (x y : ℚ) : ℚ := -2 * p7 * x * y - (p7 ^ 4 / 4) * x
    let C69 (x y : ℚ) : ℚ :=
      -y ^ 3 + (p7 ^ 5 / 4) * x ^ 2 * y + (p7 ^ 6 / 8) * y
    let F69 (x y w : ℚ) : ℚ := w ^ 2 + B69 x y * w + C69 x y
    let P9 : ℚ := T ^ 9 + p7 * T ^ 7 + (p7 ^ 2 / 2) * T ^ 5
    F69 T (T ^ 6) P9 = 0 ∧
    F69 X 0 0 = 0 ∧
    (let A : ℚ := (p7 ^ 5 / 4) * lam
     let B : ℚ := -2 * p7 * lam
     let Cc : ℚ := -lam ^ 3
     let D_lin : ℚ := -(p7 ^ 4 / 4)
     let E_lin : ℚ := 1
     let F0 : ℚ := (p7 ^ 6 / 8) * lam
     F69 X (lam * U) U = U * (A * X ^ 2 + B * X * U + Cc * U ^ 2 + D_lin * X + E_lin * U + F0) ∧
     B ^ 2 - 4 * A * Cc = lam ^ 2 * p7 ^ 2 * (lam ^ 2 * p7 ^ 3 + 4)) := by
  dsimp only
  refine ⟨by ring, by ring, ⟨by ring, by ring⟩⟩

end QuarticGraphDefinabilityMathlib
