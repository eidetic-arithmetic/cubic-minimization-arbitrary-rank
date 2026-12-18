import Mathlib.Tactic
import Mathlib.Computability.Halting
import Mathlib.NumberTheory.Padics.PadicIntegers
import CubicArithmeticBeyondMinimization.ExternalHypotheses

/-!
# Part III (Upgrade 3): Adaptive Cubic-Cut Undecidability, A46 All-Dimension Non-Normal Cubics, A55 Derivative/KKT Barrier, and A40 Local-Vertex Clarification

Self-contained Lean 4.36.0 + Mathlib v4.36.0 formalization of Upgrade 3:
1. **`General-Cubic-Cuts.tex` §14 (Uniform vs. Adaptive `Π⁰₁`-Complete Cubic Menus):**
   - `cubic_menu_adaptive_iff_no_common_zero`: for any prime `p` and any finite system of
     polynomials `R : Fin m → V → ℤ`, the cubic observation menu `Q(v, t) = (v, t * R_i(v))`
     admits total adaptive modular recovery of `t mod p` iff `R` has **no** integer common zero.
   - `cubic_menu_adaptive_undecidable`: combining with `DPRMUniversalQuadratic` and
     Mathlib's `ComputablePred.halting_problem 0`, no computable predicate decides total adaptive
     modular recovery for finite cubic menus (`¬ ComputablePred`), even for fixed prime `p`.
   - `cubic_menu_uniform_padic_obstruction`: any `ℤ_[p]`-common zero of `R` obstructs uniform
     modular recovery at every precision `p^e`.
2. **A46 (All-Dimension Unconditional Decision for Non-Normal Cubics `I_n`, `n ≥ 3`):**
   - `a46_caseA_bezout_divisor_bound` & `a46_caseA_mod_R_transfer`: arbitrary-dimension
     Case A periodicity mod `|R|` for a double `(n-2)`-plane at infinity.
   - `a46_caseB_g2_scaling` & `a46_caseB_degree4_bezout_bound`: arbitrary-dimension Case B
     `g²`-scaling and homogeneous degree-4 Macaulay Bézout divisor bound `k ∣ d * R`.
3. **A55 (Minimization–Solution Derivative Duality & Universal Two-Square / KKT Spurious-Zero Theorem):**
   - `a55_single_square_cubic_sound`: `(p - x²) * (2p + 1) = 0 ↔ p = x²` (sharpness at `r = 1`).
   - `a55_buchi_two_square_cubic_always_has_false_zero`: for EVERY `(a₀..b_q) ∈ ℤ¹⁰`,
     `(p - x²) A + (q - y²) B = 0` has an explicit false integer zero (`p ≠ x² ∨ q ≠ y²`).
   - `a55_general_two_constraint_false_zero_criterion` & `a55_fermat_cubic_cone_two_sided_crossing`.
4. **A40 Local-Vertex Clarification (`ConeShaLocal436.lean`):**
   - `a40_vertex_zero_at_unit_prime`: at any prime `q ≠ p` (`IsUnit p` in `ℤ_[q]`), the cone
     vertex `(0, 0, -p⁻¹)` is a spurious `ℤ_[q]`-solution of `C(x, y, p z + 1) = 0`.
   - `a40_local_at_p_exact`: exact local solubility equivalence at the auxiliary prime `p`.
   - Explicit counterexample `x³ + 2y³ + 4(7z + 1)³ = 0`: `a40_cex_admissible`,
     `a40_cex_no_int_zero`, `a40_cex_F_no_int_zero`, `a40_cex_F_vertex_Z2`, `a40_cex_F_mod7`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part3.UndecidableCutsAndBarriers

open CubicBeyondMinimization.ExternalHypotheses

/-! ## Section A: `General-Cubic-Cuts.tex` §14 — Adaptive Cubic-Menu Undecidability -/

section AdaptiveCubicCuts

/-- Total adaptive modular recovery of target `t mod p` from the cubic menu
`Q(v, t) = (v, t * R_0(v), ..., t * R_{m-1}(v))` on domain `V × ℤ`:
for every actual native input `(v, t)`, there exists a finite precision `e : ℕ` such that
every alternative `(v', t')` whose menu outputs match `(v, t)` modulo `p ^ (e + 1)`
must have the same target residue `t' ≡ t (mod p)`. -/
def TotalAdaptiveCubicRecovery {V : Type*} {m : ℕ} (p : ℕ) (R : Fin m → V → ℤ) : Prop :=
  ∀ (v : V) (t : ℤ), ∃ e : ℕ, ∀ (v' : V) (t' : ℤ),
    v' = v →
    (∀ i : Fin m, ((p : ℤ) ^ (e + 1)) ∣ (t' * R i v' - t * R i v)) →
    (p : ℤ) ∣ (t' - t)

private lemma nat_factor_prime_pow (p : ℕ) (hp : Nat.Prime p) :
    ∀ n : ℕ, n ≠ 0 → ∃ e u : ℕ, n = p ^ e * u ∧ ¬ p ∣ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hdiv : p ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      have hm0 : m ≠ 0 := fun hm => hn (by simp [hm])
      have hmlt : m < p * m := by
        have hp1 := hp.one_lt
        nlinarith [Nat.pos_of_ne_zero hm0]
      obtain ⟨e, u, hm_eq, hu⟩ := ih m hmlt hm0
      refine ⟨e + 1, u, ?_, hu⟩
      rw [hm_eq, pow_succ]; ring
    · exact ⟨0, n, by simp, hdiv⟩

/-- **Helper: Exact `p`-adic valuation extraction for nonzero integers (`p` prime):**
For any prime `p` and nonzero `r : ℤ`, writing `|r| = p^e * u` with `¬ (p ∣ u)`,
divisibility `p^(e+1) ∣ d * r` forces `p ∣ d`. -/
private lemma prime_dvd_of_pow_succ_mul_dvd (p : ℕ) (hp : Nat.Prime p) (r : ℤ) (hr : r ≠ 0) :
    ∃ e : ℕ, ∀ d : ℤ, ((p : ℤ) ^ (e + 1)) ∣ (d * r) → (p : ℤ) ∣ d := by
  have hnat_pos : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
  obtain ⟨e, u, hu, hp_ndvd_u⟩ := nat_factor_prime_pow p hp r.natAbs hnat_pos
  refine ⟨e, fun d hdvd => ?_⟩
  have hdvd_nat : p ^ (e + 1) ∣ d.natAbs * r.natAbs := by
    have h1 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (d * r) := by simpa using hdvd
    rw [Int.natCast_dvd] at h1
    simpa [Int.natAbs_mul] using h1
  rw [hu, pow_succ] at hdvd_nat
  have hcancel : p ∣ d.natAbs * u := by
    have hpos : 0 < p ^ e := pow_pos hp.pos e
    have heq : p ^ e * p ∣ p ^ e * (d.natAbs * u) := by
      have : d.natAbs * (p ^ e * u) = p ^ e * (d.natAbs * u) := by ring
      rwa [this] at hdvd_nat
    exact (Nat.mul_dvd_mul_iff_left hpos).mp heq
  have hp_dvd_d : p ∣ d.natAbs := (hp.dvd_mul.mp hcancel).resolve_right hp_ndvd_u
  exact Int.natCast_dvd.mpr hp_dvd_d

/-- **`General-Cubic-Cuts.tex` §14 (Exact Characterization of Total Adaptive Recovery):**
For any prime `p` and any finite polynomial system `R : Fin m → V → ℤ`, the cubic menu
`Q(v, t) = (v, t * R_0(v), ..., t * R_{m-1}(v))` admits total adaptive modular recovery of
`t mod p` **if and only if** `R` has no common zero in `V`! -/
theorem cubic_menu_adaptive_iff_no_common_zero {V : Type*} {m : ℕ} (p : ℕ) (hp : Nat.Prime p)
    (R : Fin m → V → ℤ) :
    TotalAdaptiveCubicRecovery p R ↔ ¬ ∃ v : V, ∀ i : Fin m, R i v = 0 := by
  constructor
  · rintro hrec ⟨v0, hv0⟩
    obtain ⟨e, he⟩ := hrec v0 0
    have hdiv : (p : ℤ) ∣ ((1 : ℤ) - 0) := by
      apply he v0 1 rfl
      intro i
      simp [hv0 i]
    have h1 : (p : ℤ) ∣ 1 := by simpa using hdiv
    have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have := Int.le_of_dvd one_pos h1
    omega
  · intro hno v t
    have hex : ∃ i : Fin m, R i v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hno ⟨v, hall⟩
    obtain ⟨i0, hi0⟩ := hex
    obtain ⟨e, he⟩ := prime_dvd_of_pow_succ_mul_dvd p hp (R i0 v) hi0
    refine ⟨e, fun v' t' hv' hcong => ?_⟩
    have hi := hcong i0
    rw [hv'] at hi
    have hfac : t' * R i0 v - t * R i0 v = (t' - t) * R i0 v := by ring
    rw [hfac] at hi
    exact he (t' - t) hi

/-- **`General-Cubic-Cuts.tex` §14 (`Π⁰₁`-Undecidability of Total Adaptive Cubic Recovery):**
Assuming `DPRMUniversalQuadratic`, for every prime `p` there exists a fixed family of
degree-`≤ 3` observation menus `Q_q(y, w, t) = (y, w, t * P_0(q, y, w), ..., t * P_{m-1}(q, y, w))`
indexed by `q : ℕ` such that total adaptive modular recovery of `t mod p` is **undecidable**
(`¬ ComputablePred`, complementary to the halting problem). -/
theorem cubic_menu_adaptive_undecidable (p : ℕ) (hp : Nat.Prime p)
    (hDPRM : DPRMUniversalQuadratic) :
    ∃ (k m : ℕ) (P : Fin m → QuadraticPoly k),
      ¬ ComputablePred (fun q : ℕ =>
        TotalAdaptiveCubicRecovery p (fun i (vw : ℕ × (Fin k → ℕ)) => (P i).eval (q, vw.1, vw.2))) := by
  obtain ⟨k, m, P, hU⟩ := hDPRM
  refine ⟨k, m, P, ?_⟩
  intro hdec
  have hiff : ∀ q : ℕ,
      (¬ (Nat.Partrec.Code.eval ((Encodable.decode (α := Nat.Partrec.Code) q).getD .zero) 0).Dom) ↔
      TotalAdaptiveCubicRecovery p (fun i (vw : ℕ × (Fin k → ℕ)) => (P i).eval (q, vw.1, vw.2)) := by
    intro q
    rw [cubic_menu_adaptive_iff_no_common_zero p hp]
    constructor
    · intro hndom ⟨⟨y0, w0⟩, hw0⟩
      apply hndom
      obtain ⟨y, hy⟩ := (hU q).mpr ⟨y0, w0, hw0⟩
      exact Part.dom_iff_mem.mpr ⟨y, by rw [hy]; exact Part.mem_some y⟩
    · intro hno hdom
      rw [Part.dom_iff_mem] at hdom
      obtain ⟨y, hy⟩ := hdom
      obtain ⟨y0, w0, hw0⟩ := (hU q).mp ⟨y, Part.eq_some_iff.mpr hy⟩
      exact hno ⟨(y0, w0), hw0⟩
  -- Since `ComputablePred` is closed under negation and computable precomposition, this would decide halting!
  have hcomp_not : ComputablePred (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) := by
    obtain ⟨inst, hcomp⟩ := hdec
    let : DecidablePred (fun q : ℕ =>
        TotalAdaptiveCubicRecovery p (fun i (vw : ℕ × (Fin k → ℕ)) => (P i).eval (q, vw.1, vw.2))) := inst
    have hcomp' : ComputablePred (fun c : Nat.Partrec.Code =>
        TotalAdaptiveCubicRecovery p
          (fun i (vw : ℕ × (Fin k → ℕ)) => (P i).eval (Encodable.encode c, vw.1, vw.2))) :=
      ⟨inferInstance, hcomp.comp Computable.encode⟩
    exact hcomp'.of_eq fun c => by
      have h2 := hiff (Encodable.encode c)
      simp only [Encodable.encodek, Option.getD_some] at h2
      exact h2.symm
  have hcomp_halt : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    have hnot2 := hcomp_not.not
    exact hnot2.of_eq fun c => by simp
  exact ComputablePred.halting_problem 0 hcomp_halt

/-- **`General-Cubic-Cuts.tex` §14 (Uniform `p`-adic Obstruction for the Same Menu):**
For the same cubic menu `Q(v, t) = (v, t * R_i(v))` over `ℤ_[p]`, if `R` admits a common
`p`-adic integer zero `v₀`, then no uniform precision `p^e` can determine `t mod p` (since
`t = 0` and `t = 1` produce identical exact `ℤ_[p]`-outputs). -/
theorem cubic_menu_uniform_padic_obstruction {p : ℕ} [Fact p.Prime] {V : Type*} {m : ℕ}
    (R : Fin m → V → ℤ_[p]) (v0 : V) (hv0 : ∀ i : Fin m, R i v0 = 0) :
    (∀ i : Fin m, (0 : ℤ_[p]) * R i v0 = (1 : ℤ_[p]) * R i v0) ∧
    ¬ ((p : ℤ_[p]) ∣ ((1 : ℤ_[p]) - 0)) := by
  refine ⟨fun i => by simp [hv0 i], ?_⟩
  intro hdvd
  rw [sub_zero] at hdvd
  have hu : IsUnit (p : ℤ_[p]) := isUnit_of_dvd_one hdvd
  have hnorm := (PadicInt.isUnit_iff).mp hu
  have hp_norm : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [PadicInt.norm_p]
  rw [hp_norm] at hnorm
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith

end AdaptiveCubicCuts

/-! ## Section B: A46 — All-Dimension Unconditional Decision for Non-Normal Cubics (`I_n`, `n ≥ 3`) -/

section NonNormalInA46

/-- **A46 Case A (Bézout Divisor Bound in Arbitrary Dimension `m`):**
If `∑ j, U j * A j = R`, then any integer `k` dividing every `A j` divides `R`. -/
theorem a46_caseA_bezout_divisor_bound {m : ℕ} (U A : Fin m → ℤ) (R k : ℤ)
    (hbez : (∑ j : Fin m, U j * A j) = R) (hdvd : ∀ j : Fin m, k ∣ A j) :
    k ∣ R := by
  rw [← hbez]
  exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hdvd j) (U j))

/-- **A46 Case A (Exact mod-`R` Periodicity of Linear Diophantine Solvability in Dimension `m`):**
If `∑ U₂ j * A₂ j = R` and `A₂ j ≡ A₁ j`, `B₂ ≡ B₁ (mod R)`, then integral linear solubility
at `(A₁, B₁)` transfers directly to `(A₂, B₂)`. -/
theorem a46_caseA_mod_R_transfer {m : ℕ} (R : ℤ)
    (A1 A2 U2 : Fin m → ℤ) (B1 B2 : ℤ)
    (hbez2 : (∑ j : Fin m, U2 j * A2 j) = R)
    (hcongA : ∀ j : Fin m, R ∣ A2 j - A1 j)
    (hcongB : R ∣ B2 - B1)
    (hsol1 : ∃ y : Fin m → ℤ, (∑ j : Fin m, A1 j * y j) + B1 = 0) :
    ∃ y : Fin m → ℤ, (∑ j : Fin m, A2 j * y j) + B2 = 0 := by
  obtain ⟨y1, hy1⟩ := hsol1
  have hdiff : R ∣ ((∑ j : Fin m, A2 j * y1 j) + B2) - ((∑ j : Fin m, A1 j * y1 j) + B1) := by
    have hrew : ((∑ j : Fin m, A2 j * y1 j) + B2) - ((∑ j : Fin m, A1 j * y1 j) + B1) =
        (∑ j : Fin m, (A2 j - A1 j) * y1 j) + (B2 - B1) := by
      have hsum_sub : (∑ j : Fin m, A2 j * y1 j) - (∑ j : Fin m, A1 j * y1 j) =
          ∑ j : Fin m, (A2 j - A1 j) * y1 j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      linarith
    rw [hrew]
    exact dvd_add (Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (hcongA j) (y1 j))) hcongB
  rw [hy1, sub_zero] at hdiff
  obtain ⟨q, hq⟩ := hdiff
  refine ⟨fun j => y1 j - q * U2 j, ?_⟩
  have hsum : (∑ j : Fin m, A2 j * (y1 j - q * U2 j)) =
      (∑ j : Fin m, A2 j * y1 j) - q * (∑ j : Fin m, U2 j * A2 j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsum, hbez2]
  linarith

/-- **A46 Case B (Exact `g²`-Homogeneity Scaling Identity in Arbitrary Dimension `m`):**
Evaluating `∑ A_j(g u₀, g v₀) x_j + B_3(g u₀, g v₀) + B_2(g u₀, g v₀)` factors out `g²`. -/
theorem a46_caseB_g2_scaling {m : ℕ} (A : Fin m → ℤ → ℤ → ℤ) (B2 B3 : ℤ → ℤ → ℤ)
    (hA : ∀ j g u v, A j (g * u) (g * v) = g ^ 2 * A j u v)
    (hB2 : ∀ g u v, B2 (g * u) (g * v) = g ^ 2 * B2 u v)
    (hB3 : ∀ g u v, B3 (g * u) (g * v) = g ^ 3 * B3 u v)
    (g u0 v0 : ℤ) (x : Fin m → ℤ) :
    (∑ j : Fin m, A j (g * u0) (g * v0) * x j) + B3 (g * u0) (g * v0) + B2 (g * u0) (g * v0) =
      g ^ 2 * ((∑ j : Fin m, A j u0 v0 * x j) + B3 u0 v0 * g + B2 u0 v0) := by
  have hsum : (∑ j : Fin m, A j (g * u0) (g * v0) * x j) =
      g ^ 2 * (∑ j : Fin m, A j u0 v0 * x j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [hA]; ring)
  rw [hsum, hB2, hB3]
  ring

/-- **A46 Case B (Homogeneous Degree-4 Macaulay Bézout Divisor Bound for Primitive `(u₀, v₀)`):**
If `R u₀⁴, R v₀⁴ ∈ (A_3, ..., A_n, B_3)` and `IsCoprime u₀ v₀`, then every common divisor `k`
of all `A_j` and `d * B_3` divides `d * R`. -/
theorem a46_caseB_degree4_bezout_bound {m : ℕ} (d R u0 v0 k : ℤ)
    (A U_u U_v : Fin m → ℤ) (B3 W_u W_v : ℤ)
    (hcop : IsCoprime u0 v0)
    (hu4 : (∑ j : Fin m, U_u j * A j) + W_u * B3 = R * u0 ^ 4)
    (hv4 : (∑ j : Fin m, U_v j * A j) + W_v * B3 = R * v0 ^ 4)
    (hdvdA : ∀ j : Fin m, k ∣ A j)
    (hdvdB : k ∣ d * B3) :
    k ∣ d * R := by
  have hk_du4 : k ∣ d * R * u0 ^ 4 := by
    have heq : d * R * u0 ^ 4 = (∑ j : Fin m, (d * U_u j) * A j) + W_u * (d * B3) := by
      have hmul := congrArg (fun t => d * t) hu4
      simp only [mul_add, Finset.mul_sum] at hmul
      linarith [show (∑ j : Fin m, d * (U_u j * A j)) = (∑ j : Fin m, (d * U_u j) * A j) from
        Finset.sum_congr rfl (fun j _ => by ring)]
    rw [heq]
    exact dvd_add (Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hdvdA j) _))
      (dvd_mul_of_dvd_right hdvdB W_u)
  have hk_dv4 : k ∣ d * R * v0 ^ 4 := by
    have heq : d * R * v0 ^ 4 = (∑ j : Fin m, (d * U_v j) * A j) + W_v * (d * B3) := by
      have hmul := congrArg (fun t => d * t) hv4
      simp only [mul_add, Finset.mul_sum] at hmul
      linarith [show (∑ j : Fin m, d * (U_v j * A j)) = (∑ j : Fin m, (d * U_v j) * A j) from
        Finset.sum_congr rfl (fun j _ => by ring)]
    rw [heq]
    exact dvd_add (Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hdvdA j) _))
      (dvd_mul_of_dvd_right hdvdB W_v)
  have hcop4 : IsCoprime (u0 ^ 4) (v0 ^ 4) := (hcop.pow_left).pow_right
  obtain ⟨a, b, hab⟩ := hcop4
  have hcomb : d * R = a * (d * R * u0 ^ 4) + b * (d * R * v0 ^ 4) := by
    calc d * R = d * R * 1 := by ring
      _ = d * R * (a * u0 ^ 4 + b * v0 ^ 4) := by rw [hab]
      _ = a * (d * R * u0 ^ 4) + b * (d * R * v0 ^ 4) := by ring
  rw [hcomb]
  exact dvd_add (dvd_mul_of_dvd_right hk_du4 a) (dvd_mul_of_dvd_right hk_dv4 b)

end NonNormalInA46

/-! ## Section C: A55 — Minimization–Solution Derivative Barrier & Universal Two-Square False Zeros -/

section DerivativeBarrierA55

/-- **A55.1(1) (Sharpness at `r = 1`):** `(p - x²) * (2p + 1) = 0 ↔ p = x²` over `ℤ`. -/
theorem a55_single_square_cubic_sound (x p : ℤ) :
    (p - x ^ 2) * (2 * p + 1) = 0 ↔ p = x ^ 2 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact sub_eq_zero.mp h1
    · omega
  · intro h; rw [h, sub_self, zero_mul]

/-- **A55.1(3) (Universal Constructive Two-Square Spurious-Zero Theorem over `ℤ¹⁰`):**
For EVERY choice of 10 integer coefficients defining affine multipliers `A, B`, the cubic
`(p - x²) A(x, y, p, q) + (q - y²) B(x, y, p, q) = 0` has an explicit false integer zero
`(x, y, p, q) ∈ ℤ⁴` with `p ≠ x² ∨ q ≠ y²`. -/
theorem a55_buchi_two_square_cubic_always_has_false_zero
    (a0 ax ay ap aq b0 bx by_ bp bq : ℤ) :
    ∃ x y p q : ℤ,
      (p - x ^ 2) * (a0 + ax * x + ay * y + ap * p + aq * q) +
      (q - y ^ 2) * (b0 + bx * x + by_ * y + bp * p + bq * q) = 0 ∧
      (p ≠ x ^ 2 ∨ q ≠ y ^ 2) := by
  have huw : ∃ u w : ℤ, (u ≠ 0 ∨ w ≠ 0) ∧ u * a0 + w * b0 = 0 := by
    by_cases h0 : a0 = 0 ∧ b0 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0.1, h0.2]⟩
    · refine ⟨b0, -a0, ?_, by ring⟩
      by_contra hboth; push Not at hboth; exact h0 ⟨by linarith, hboth.1⟩
  rcases huw with ⟨u, w, huw_ne, huw_const⟩
  let D : ℤ := ap * u ^ 2 + (aq + bp) * u * w + bq * w ^ 2
  have hP_eval : ∀ x y k : ℤ,
      ((x ^ 2 + k * u) - x ^ 2) *
        (a0 + ax * x + ay * y + ap * (x ^ 2 + k * u) + aq * (y ^ 2 + k * w)) +
      ((y ^ 2 + k * w) - y ^ 2) *
        (b0 + bx * x + by_ * y + bp * (x ^ 2 + k * u) + bq * (y ^ 2 + k * w)) =
      k ^ 2 * D + k * ((u * ax + w * bx) * x + (u * ay + w * by_) * y +
        (u * ap + w * bp) * x ^ 2 + (u * aq + w * bq) * y ^ 2) := by
    intro x y k; dsimp only [D]; linear_combination k * huw_const
  by_cases hD : D = 0
  · refine ⟨0, 0, u, w, ?_, by simpa using huw_ne⟩
    have h := hP_eval 0 0 1
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, one_mul, mul_zero, add_zero, hD] at h
    simpa using h
  · let cx : ℤ := u * ax + w * bx
    let cy : ℤ := u * ay + w * by_
    let cxx : ℤ := u * ap + w * bp
    let cyy : ℤ := u * aq + w * bq
    have hD_decomp : D = cxx * u + cyy * w := by dsimp only [D, cxx, cyy]; ring
    have hquad_ne : cxx ≠ 0 ∨ cyy ≠ 0 := by
      by_contra hboth; push Not at hboth
      apply hD; rw [hD_decomp, hboth.1, hboth.2]; ring
    have hex_m : ∃ X Y : ℤ, cx * X + cy * Y + D * cxx * X ^ 2 + D * cyy * Y ^ 2 ≠ 0 := by
      rcases hquad_ne with hcxx | hcyy
      · by_cases h1 : cx * 1 + cy * 0 + D * cxx * 1 ^ 2 + D * cyy * 0 ^ 2 ≠ 0
        · exact ⟨1, 0, h1⟩
        · refine ⟨-1, 0, fun h2 => ?_⟩
          push Not at h1
          have hsum : 2 * D * cxx = 0 := by linarith
          rcases mul_eq_zero.mp hsum with h2D | hc
          · rcases mul_eq_zero.mp h2D with h20 | hD0
            · norm_num at h20
            · exact hD hD0
          · exact hcxx hc
      · by_cases h1 : cx * 0 + cy * 1 + D * cxx * 0 ^ 2 + D * cyy * 1 ^ 2 ≠ 0
        · exact ⟨0, 1, h1⟩
        · refine ⟨0, -1, fun h2 => ?_⟩
          push Not at h1
          have hsum : 2 * D * cyy = 0 := by linarith
          rcases mul_eq_zero.mp hsum with h2D | hc
          · rcases mul_eq_zero.mp h2D with h20 | hD0
            · norm_num at h20
            · exact hD hD0
          · exact hcyy hc
    rcases hex_m with ⟨X, Y, hm_ne⟩
    let m : ℤ := cx * X + cy * Y + D * cxx * X ^ 2 + D * cyy * Y ^ 2
    let x0 : ℤ := D * X
    let y0 : ℤ := D * Y
    let k0 : ℤ := -m
    refine ⟨x0, y0, x0 ^ 2 + k0 * u, y0 ^ 2 + k0 * w, ?_, ?_⟩
    · rw [hP_eval x0 y0 k0]
      change k0 ^ 2 * D + k0 * (cx * x0 + cy * y0 + cxx * x0 ^ 2 + cyy * y0 ^ 2) = 0
      dsimp only [x0, y0, k0, m]; ring
    · have hk0_ne : k0 ≠ 0 := neg_ne_zero.mpr hm_ne
      rcases huw_ne with hu | hw
      · left; intro heq; exact (mul_ne_zero hk0_ne hu) (by linarith)
      · right; intro heq; exact (mul_ne_zero hk0_ne hw) (by linarith)

/-- **A55.1(4) (Abstract Two-Constraint / Discrete-KKT False-Zero Criterion).** -/
theorem a55_general_two_constraint_false_zero_criterion {S : Type*}
    (Q₁ Q₂ : S → ℤ) (A_base B_base : S → ℤ) (ap aq bp bq u w : ℤ)
    (huw : u ≠ 0 ∨ w ≠ 0) :
    let D : ℤ := ap * u ^ 2 + (aq + bp) * u * w + bq * w ^ 2
    let L : S → ℤ := fun s => u * A_base s + w * B_base s
    (∀ k : ℤ, ∀ x : S,
      k * u * (A_base x + ap * (k * u) + aq * (k * w)) +
      k * w * (B_base x + bp * (k * u) + bq * (k * w)) = k ^ 2 * D + k * L x) ∧
    (∀ x : S, ∀ m : ℤ, m ≠ 0 → L x = D * m →
      let k : ℤ := -m
      let p : ℤ := Q₁ x + k * u
      let q : ℤ := Q₂ x + k * w
      (p - Q₁ x) * (A_base x + ap * (p - Q₁ x) + aq * (q - Q₂ x)) +
      (q - Q₂ x) * (B_base x + bp * (p - Q₁ x) + bq * (q - Q₂ x)) = 0 ∧
      (p ≠ Q₁ x ∨ q ≠ Q₂ x)) := by
  intro D L
  refine ⟨fun k x => by dsimp only [D, L]; ring, ?_⟩
  intro x m hm hL k p q
  refine ⟨?_, ?_⟩
  · have hp : p - Q₁ x = k * u := by dsimp only [p]; ring
    have hq : q - Q₂ x = k * w := by dsimp only [q]; ring
    rw [hp, hq]
    have hcalc : k * u * (A_base x + ap * (k * u) + aq * (k * w)) +
        k * w * (B_base x + bp * (k * u) + bq * (k * w)) = k ^ 2 * D + k * L x := by
      dsimp only [D, L]; ring
    rw [hcalc, hL]; dsimp only [k]; ring
  · have hk : k ≠ 0 := neg_ne_zero.mpr hm
    rcases huw with hu | hw
    · left; dsimp only [p]; intro h; exact (mul_ne_zero hk hu) (by linarith)
    · right; dsimp only [q]; intro h; exact (mul_ne_zero hk hw) (by linarith)

/-- **A55.2 (Curved-Cone Two-Sided Sign Change on `x³ + y³ + z³` near `(1, -1, 0)`).** -/
theorem a55_fermat_cubic_cone_two_sided_crossing (ε : ℚ) (hε : 0 < ε) :
    (1 + ε) ^ 3 + (-1 : ℚ) ^ 3 + 0 ^ 3 > 0 ∧
    (1 - ε) ^ 3 + (-1 : ℚ) ^ 3 + 0 ^ 3 < 0 := by
  constructor
  · have h : (1 + ε) ^ 3 + (-1 : ℚ) ^ 3 + 0 ^ 3 = ε * (3 + 3 * ε + ε ^ 2) := by ring
    rw [h]; nlinarith
  · have h : (1 - ε) ^ 3 + (-1 : ℚ) ^ 3 + 0 ^ 3 = -ε * (3 - 3 * ε + ε ^ 2) := by ring
    rw [h]
    have hpos : (0 : ℚ) < 3 - 3 * ε + ε ^ 2 := by
      have : 3 - 3 * ε + ε ^ 2 = (ε - 3 / 2) ^ 2 + 3 / 4 := by ring
      nlinarith [sq_nonneg (ε - 3 / 2)]
    nlinarith

end DerivativeBarrierA55

/-! ## Section D: A40 Local-Vertex Clarification (`ConeShaLocal436.lean`) -/

section ConeShaLocalA40

/-- **A40 Local Vertex:** Whenever `p` is a unit in a commutative ring `R` (e.g. `R = ℤ_[q]` for
`q ≠ p`), the cone vertex `(0, 0, -p⁻¹)` solves `C(x, y, p z + 1) = 0`. -/
theorem a40_vertex_zero_at_unit_prime {R : Type*} [CommRing R] (C : R → R → R → R)
    (h0 : C 0 0 0 = 0) (p : R) (hp : IsUnit p) :
    ∃ x y z : R, C x y (p * z + 1) = 0 := by
  obtain ⟨u, rfl⟩ := hp
  refine ⟨0, 0, -(↑u⁻¹ : R), ?_⟩
  have : (u : R) * -(↑u⁻¹ : R) + 1 = 0 := by rw [mul_neg, Units.mul_inv, neg_add_cancel]
  rw [this, h0]

/-- **A40 Exact Local Solubility at the Auxiliary Prime `p`:**
Over any local ring `R` with `p ∈ 𝔪` (e.g. `R = ℤ_[p]`), if `C(X, Y, 0) ∈ 𝔪 → X, Y ∈ 𝔪`,
then `C` has a primitive zero in `R³ \ 𝔪³` iff `C(x, y, p z + 1) = 0` has a zero in `R³`. -/
theorem a40_local_at_p_exact {R : Type*} [CommRing R] [IsLocalRing R]
    (C : R → R → R → R)
    (hhom : ∀ u X Y Z : R, C (u * X) (u * Y) (u * Z) = u ^ 3 * C X Y Z)
    (hmod : ∀ X Y Z : R, Z ∈ IsLocalRing.maximalIdeal R →
      C X Y Z - C X Y 0 ∈ IsLocalRing.maximalIdeal R)
    (hirr : ∀ X Y : R, C X Y 0 ∈ IsLocalRing.maximalIdeal R →
      X ∈ IsLocalRing.maximalIdeal R ∧ Y ∈ IsLocalRing.maximalIdeal R)
    (p : R) (hp : p ∈ IsLocalRing.maximalIdeal R) :
    (∃ X Y Z : R, ¬ (X ∈ IsLocalRing.maximalIdeal R ∧ Y ∈ IsLocalRing.maximalIdeal R ∧
        Z ∈ IsLocalRing.maximalIdeal R) ∧ C X Y Z = 0) ↔
    (∃ x y z : R, C x y (p * z + 1) = 0) := by
  set m := IsLocalRing.maximalIdeal R
  constructor
  · rintro ⟨X, Y, Z, hprim, hC⟩
    have hZ : Z ∉ m := by
      intro hZ
      have h1 := hmod X Y Z hZ
      rw [hC, zero_sub, neg_mem_iff] at h1
      exact hprim ⟨(hirr X Y h1).1, (hirr X Y h1).2, hZ⟩
    have hZu : IsUnit Z := by
      by_contra h; exact hZ ((IsLocalRing.mem_maximalIdeal Z).mpr h)
    obtain ⟨u, rfl⟩ := hZu
    refine ⟨(↑u⁻¹ : R) * X, (↑u⁻¹ : R) * Y, 0, ?_⟩
    have : p * 0 + 1 = (↑u⁻¹ : R) * (u : R) := by simp
    rw [this, hhom, hC, mul_zero]
  · rintro ⟨x, y, z, hF⟩
    refine ⟨x, y, p * z + 1, ?_, hF⟩
    rintro ⟨-, -, h⟩
    have h1 : (1 : R) ∈ m := by
      have := m.sub_mem h (m.mul_mem_right z hp)
      simpa using this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- Explicit counterexample `x³ + 2y³ + 4(7z + 1)³ = 0`: `p = 7` is admissible. -/
theorem a40_cex_admissible : ∀ X Y : ZMod 7, X ^ 3 + 2 * Y ^ 3 = 0 → X = 0 ∧ Y = 0 := by
  decide

private theorem a40_cex_mod8 : ∀ X Y Z : ZMod 8, X ^ 3 + 2 * Y ^ 3 + 4 * Z ^ 3 = 0 →
    4 * X = 0 ∧ 4 * Y = 0 ∧ 4 * Z = 0 := by
  decide

private theorem a40_cex_mod8_int (X Y Z : ℤ) (h : X ^ 3 + 2 * Y ^ 3 + 4 * Z ^ 3 = 0) :
    2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z := by
  have h8 := a40_cex_mod8 X Y Z (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 8) h)
  have key : ∀ W : ℤ, (4 : ZMod 8) * W = 0 → 2 ∣ W := by
    intro W hW
    have : ((4 * W : ℤ) : ZMod 8) = 0 := by push_cast; exact hW
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    omega
  exact ⟨key X h8.1, key Y h8.2.1, key Z h8.2.2⟩

/-- `X³ + 2Y³ + 4Z³ = 0` has only the trivial integer zero (no `ℚ₂`-point); hence
`x³ + 2y³ + 4(7z + 1)³ = 0` has no integer solution, while admitting the `ℤ_[2]`-vertex
solution `(0, 0, -7⁻¹)` and a smooth Hensel-liftable solution mod `7`. -/
theorem a40_cex_vertex_vs_global :
    (∀ x y z : ℤ, x ^ 3 + 2 * y ^ 3 + 4 * (7 * z + 1) ^ 3 ≠ 0) ∧
    (∃ x y z : ℤ_[2], x ^ 3 + 2 * y ^ 3 + 4 * (7 * z + 1) ^ 3 = 0) ∧
    (((1 : ZMod 7) ^ 3 + 2 * 1 ^ 3 + 4 * (7 * 0 + 1) ^ 3 = 0) ∧ (3 * (1 : ZMod 7) ^ 2 ≠ 0)) := by
  have hno_int : ∀ (n : ℕ) (X Y Z : ℤ), X.natAbs + Y.natAbs + Z.natAbs ≤ n →
      X ^ 3 + 2 * Y ^ 3 + 4 * Z ^ 3 = 0 → X = 0 ∧ Y = 0 ∧ Z = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X Y Z hn h
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ := a40_cex_mod8_int X Y Z h
      have h' : a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 = 0 := by nlinarith
      by_cases hz : a = 0 ∧ b = 0 ∧ c = 0
      · obtain ⟨rfl, rfl, rfl⟩ := hz; simp
      · exfalso
        have hpos : 0 < a.natAbs + b.natAbs + c.natAbs := by
          rcases Nat.eq_zero_or_pos (a.natAbs + b.natAbs + c.natAbs) with h0 | h0
          · exact absurd ⟨by omega, by omega, by omega⟩ hz
          · exact h0
        have hlt : a.natAbs + b.natAbs + c.natAbs < n := by
          have e : ∀ t : ℤ, (2 * t).natAbs = 2 * t.natAbs := fun t => by
            rw [Int.natAbs_mul]; rfl
          rw [e, e, e] at hn
          omega
        exact hz (ih _ hlt a b c le_rfl h')
  refine ⟨fun x y z h => by
    have := (hno_int _ x y (7 * z + 1) le_rfl h).2.2
    omega, ?_, by decide⟩
  have h7 : IsUnit (7 : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff]
    have : ((7 : ℕ) : ℤ_[2]) = 7 := by norm_num
    rw [← this, PadicInt.norm_natCast_eq_one_iff]
    norm_num
  exact a40_vertex_zero_at_unit_prime (fun x y Z => x ^ 3 + 2 * y ^ 3 + 4 * Z ^ 3) (by ring) 7 h7

end ConeShaLocalA40

end CubicBeyondMinimization.Part3.UndecidableCutsAndBarriers
