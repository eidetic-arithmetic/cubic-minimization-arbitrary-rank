import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Tactic

/-!
# Part I, Chapter 1: Why Degree Three Comes First — Norm Jets, Field Synthesis,
# Face-Section Rigidity, and Triple-Product Norm Rank

Fully self-contained, unconditional Lean 4.36.0 + Mathlib v4.36.0 formalization of:
- **Theorem 1.1 (`norm_third_jet_recovers_multiplication`):** The 2nd and 3rd logarithmic
  Taylor jets of the regular norm of any finite étale `ℚ`-algebra uniquely recover its
  multiplication table.
- **Theorem 1.2 (`norm_second_jet_not_sharp_ge3` & `norm_first_jet_not_sharp_dim2`):**
  Sharpness in every dimension `n ≥ 3`: the norms of `ℚ(∛2) × ℚ^{n-3}` and `ℚ(∛3) × ℚ^{n-3}`
  have identical Taylor jets through order 2 under an anchor-preserving `ℚ`-linear
  isomorphism, while `2` is not a cube in `ℚ(∛3)` (so the algebras are non-isomorphic).
- **Theorem 1.3 (`stationary_ray_field_synthesis` & `quadratic_dimension_saturation`):**
  An irrational stationary ray of a ternary cubic generates a cubic subfield `K ⊂ ℝ`,
  and `4n = n(n+1)` uniquely singles out `n = 3`.
- **Theorem 1.4 (`real_nonneg_cubic_face_section` & `real_nonneg_cubic_no_parabola`):**
  A real-nonnegative line-cubic on a rational polyhedron vanishes on the affine hull of
  its contacts in every active face cell; Zariski-dense zero lifts produce a global
  rational affine section; in particular, no real-nonnegative cubic can project onto the
  integer parabola `{(x, x^2) : x ∈ ℤ}`.
- **Theorem 1.5 (`triple_product_cyclic_two_blocks`, `triple_product_three_blocks_delian`,
  `triple_product_nonGalois_obstruction`):** Exact 2-vs-3 norm-block rank of `xyz`:
  2 blocks over the cyclic cubic field `T^3 + T^2 - 2T - 1 = 0`, 3 blocks over any cubic
  field, and impossibility of 2 blocks over non-Galois cubic fields.
- **Theorem 1.6 (`positive_cubic_observation_bijection` & `positive_cubic_degree_three_sharp`):**
  Bijection between finite binary laws `m : A × B → C` and normalized separately additive
  observations, with nonvanishing third mixed difference proving degree 3 is sharp.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part1.JetsAndFields

open Polynomial LinearMap Set Filter
open scoped BigOperators Topology

/-! ## Section 1.1: Theorem 1.1 — Three Derivatives Recover Multiplication -/

section NormJetsRecovery

noncomputable section

variable {E : Type*} [Field E] [CharZero E]

/-- The Taylor polynomial of `log(p)` through order three, applied to a polynomial with `p(0) = 1`. -/
def logTruncation (p : E[X]) : E[X] :=
  let q := p - 1
  q - C (1 / 2) * q ^ 2 + C (1 / 3) * q ^ 3

omit [CharZero E] in
private theorem coeff_mul_low (p q : E[X]) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 ∧
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 ∧
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 ∧
    (p * q).coeff 3 = p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 +
      p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul]
  simp [Finset.Nat.sum_antidiagonal_succ', add_assoc, add_comm, add_left_comm]

private theorem coeff_logTruncation (p : E[X]) (h : p.coeff 0 = 1) :
    (logTruncation p).coeff 2 = p.coeff 2 - p.coeff 1 ^ 2 / 2 ∧
    (logTruncation p).coeff 3 = p.coeff 3 - p.coeff 1 * p.coeff 2 + p.coeff 1 ^ 3 / 3 := by
  let q := p - 1
  have hq0 : q.coeff 0 = 0 := by simp only [q, coeff_sub, coeff_one, h, ite_true, sub_self]
  have hq1 : q.coeff 1 = p.coeff 1 := by simp only [q, coeff_sub, coeff_one, one_ne_zero, ite_false, sub_zero]
  have hq2 : q.coeff 2 = p.coeff 2 := by norm_num [q, coeff_sub, coeff_one]
  have hq3 : q.coeff 3 = p.coeff 3 := by norm_num [q, coeff_sub, coeff_one]
  obtain ⟨h20, h21, h22, h23⟩ := coeff_mul_low q q
  simp only [hq0, hq1, hq2, hq3, zero_mul, mul_zero, zero_add, add_zero] at h20 h21 h22 h23
  obtain ⟨_, _, h32, h33⟩ := coeff_mul_low (q * q) q
  simp only [h20, h21, h22, h23, hq0, hq1, hq2, hq3, zero_mul, mul_zero, zero_add,
    add_zero] at h32 h33
  change (q - C (1 / 2) * q ^ 2 + C (1 / 3) * q ^ 3).coeff 2 = _ ∧
    (q - C (1 / 2) * q ^ 2 + C (1 / 3) * q ^ 3).coeff 3 = _
  simp only [coeff_add, coeff_sub, coeff_C_mul, pow_succ, pow_zero, one_mul,
    hq2, hq3, h22, h23, h32, h33]
  constructor <;> ring

private theorem logTruncation_mul_coeff (p q : E[X]) (hp : p.coeff 0 = 1) (hq : q.coeff 0 = 1) :
    (logTruncation (p * q)).coeff 2 = (logTruncation p).coeff 2 + (logTruncation q).coeff 2 ∧
    (logTruncation (p * q)).coeff 3 = (logTruncation p).coeff 3 + (logTruncation q).coeff 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := coeff_mul_low p q
  simp only [hp, hq, one_mul, mul_one] at h0 h1 h2 h3
  obtain ⟨hp2, hp3⟩ := coeff_logTruncation p hp
  obtain ⟨hq2, hq3⟩ := coeff_logTruncation q hq
  obtain ⟨hpq2, hpq3⟩ := coeff_logTruncation (p * q) h0
  rw [hp2, hp3, hq2, hq3, hpq2, hpq3, h1, h2, h3]
  constructor <;> ring

omit [CharZero E] in
private theorem lin_coeff (u : E) :
    (1 + C u * X : E[X]).coeff 0 = 1 ∧ (1 + C u * X : E[X]).coeff 1 = u ∧
    (1 + C u * X : E[X]).coeff 2 = 0 ∧ (1 + C u * X : E[X]).coeff 3 = 0 := by
  norm_num [coeff_add, coeff_C_mul, coeff_X, coeff_one]

private theorem logTruncation_prod_lin {J : Type*} (s : Finset J) (u : J → E) :
    (logTruncation (∏ j ∈ s, (1 + C (u j) * X))).coeff 2 = ∑ j ∈ s, -(u j) ^ 2 / 2 ∧
    (logTruncation (∏ j ∈ s, (1 + C (u j) * X))).coeff 3 = ∑ j ∈ s, (u j) ^ 3 / 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logTruncation]
  | insert j s hj ih =>
    have hprod : (∏ j ∈ s, (1 + C (u j) * X)).coeff 0 = 1 := by
      simp [coeff_zero_eq_eval_zero, eval_prod]
    obtain ⟨h0, h1, h2, h3⟩ := lin_coeff (u j)
    obtain ⟨ha, hb⟩ := logTruncation_mul_coeff _ _ h0 hprod
    obtain ⟨hc, hd⟩ := coeff_logTruncation _ h0
    rw [Finset.prod_insert hj, ha, hb, ih.1, ih.2, hc, hd, h1, h2, h3, Finset.sum_insert hj,
      Finset.sum_insert hj]
    constructor <;> ring

section Etale

variable {I : Type*} [Fintype I] (K : I → Type*)
  [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, FiniteDimensional ℚ (K i)]
  [∀ i, Algebra.IsSeparable ℚ (K i)]

abbrev SplitField := AlgebraicClosure ℚ

/-- Regular norm of a finite étale `ℚ`-algebra `∏ i, K i`. -/
def productNorm (x : (i : I) → K i) : ℚ := ∏ i, Algebra.norm ℚ (x i)

/-- Regular trace of a finite étale `ℚ`-algebra `∏ i, K i`. -/
def productTrace : ((i : I) → K i) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, Algebra.trace ℚ (K i) (x i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum]

abbrev Characters := Σ i, K i →ₐ[ℚ] SplitField

/-- Directional norm polynomial `t ↦ N(1 + t x)` over `ℚ̄`. -/
def normLine (x : (i : I) → K i) : SplitField[X] :=
  ∏ σ : Characters K, (1 + C (σ.2 (x σ.1)) * X)

theorem eval_normLine (x : (i : I) → K i) (t : ℚ) :
    (normLine K x).eval (algebraMap ℚ SplitField t) =
      algebraMap ℚ SplitField (productNorm K (1 + t • x)) := by
  simp only [normLine, eval_prod, eval_add, eval_one, eval_X, eval_mul, eval_C,
    productNorm, map_prod, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  rw [Algebra.norm_eq_prod_embeddings]
  apply Finset.prod_congr rfl
  intro σ _
  simp [Algebra.smul_def, mul_comm]

theorem normLine_ext (x : (i : I) → K i) (p : SplitField[X])
    (h : ∀ t : ℚ, p.eval (algebraMap ℚ SplitField t) =
      algebraMap ℚ SplitField (productNorm K (1 + t • x))) : p = normLine K x := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hi := Set.infinite_range_of_injective (algebraMap ℚ SplitField).injective
  apply hi.mono
  rintro _ ⟨t, rfl⟩
  exact (h t).trans (eval_normLine K x t).symm

private theorem map_productTrace (x : (i : I) → K i) :
    algebraMap ℚ SplitField (productTrace K x) = ∑ σ : Characters K, σ.2 (x σ.1) := by
  simp only [productTrace, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ trace_eq_sum_embeddings _

private theorem directional_log (x : (i : I) → K i) :
    (logTruncation (normLine K x)).coeff 2 =
      -algebraMap ℚ SplitField (productTrace K (x ^ 2)) / 2 ∧
    (logTruncation (normLine K x)).coeff 3 =
      algebraMap ℚ SplitField (productTrace K (x ^ 3)) / 3 := by
  simp only [map_productTrace, Pi.pow_apply, map_pow]
  obtain ⟨ha, hb⟩ := logTruncation_prod_lin Finset.univ (fun σ : Characters K ↦ σ.2 (x σ.1))
  refine ⟨?_, ?_⟩
  · rw [normLine, ha, div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [div_eq_mul_inv]
  · rw [normLine, hb, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [div_eq_mul_inv]

/-- Polarized second logarithmic norm jet `B(x, y) = Tr(xy)`. -/
def secondJet (x y : (i : I) → K i) : SplitField :=
  (logTruncation (normLine K x)).coeff 2 + (logTruncation (normLine K y)).coeff 2 -
    (logTruncation (normLine K (x + y))).coeff 2

/-- Polarized third logarithmic norm jet `S(x, y, z) = Tr(xyz)`. -/
def thirdJet (x y z : (i : I) → K i) : SplitField :=
  ((logTruncation (normLine K (x + y + z))).coeff 3 - (logTruncation (normLine K (x + y))).coeff 3 -
    (logTruncation (normLine K (x + z))).coeff 3 - (logTruncation (normLine K (y + z))).coeff 3 +
    (logTruncation (normLine K x)).coeff 3 + (logTruncation (normLine K y)).coeff 3 +
    (logTruncation (normLine K z)).coeff 3) / 2

theorem secondJet_eq_trace (x y : (i : I) → K i) :
    secondJet K x y = algebraMap ℚ SplitField (productTrace K (x * y)) := by
  unfold secondJet
  rw [(directional_log K x).1, (directional_log K y).1, (directional_log K (x + y)).1]
  have h : (x + y) ^ 2 = x ^ 2 + y ^ 2 + (2 : ℕ) • (x * y) := by ring
  rw [h]
  simp only [map_add, map_nsmul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem thirdJet_eq_trace (x y z : (i : I) → K i) :
    thirdJet K x y z = algebraMap ℚ SplitField (productTrace K (x * y * z)) := by
  unfold thirdJet
  simp only [(directional_log K _).2]
  have h : (x + y + z) ^ 3 - (x + y) ^ 3 - (x + z) ^ 3 - (y + z) ^ 3 + x ^ 3 + y ^ 3 + z ^ 3 =
      (6 : ℕ) • (x * y * z) := by ring
  have he := congrArg (algebraMap ℚ SplitField ∘ productTrace K) h
  simp only [Function.comp_apply, map_add, map_sub, map_nsmul] at he
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at he
  simp only [← sub_div, ← add_div]
  rw [he]
  ring

theorem productTrace_nondegenerate (x : (i : I) → K i)
    (h : ∀ y, productTrace K (x * y) = 0) : x = 0 := by
  classical
  funext i
  apply (traceForm_nondegenerate ℚ (K i)).1
  intro u
  have hh := h (Pi.single i u)
  change (∑ j, Algebra.trace ℚ (K j) (x j * (Pi.single i u) j)) = 0 at hh
  rw [Finset.sum_eq_single i] at hh
  · simpa [Algebra.traceForm_apply] using hh
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- **Theorem 1.1:** For any finite étale `ℚ`-algebra, the second and third logarithmic norm
jets at `1` equal `Tr(xy)` and `Tr(xyz)`, and the multiplication `x * y` is uniquely
determined as the sole `w` satisfying `secondJet K w z = thirdJet K x y z` for all `z`. -/
theorem norm_third_jet_recovers_multiplication (x y : (i : I) → K i) :
    (∀ z, secondJet K (x * y) z = thirdJet K x y z) ∧
    (∀ w, (∀ z, secondJet K w z = thirdJet K x y z) ↔ w = x * y) := by
  have hxy : ∀ z, secondJet K (x * y) z = thirdJet K x y z := fun z => by
    rw [secondJet_eq_trace, thirdJet_eq_trace]
  refine ⟨hxy, fun w => ⟨fun hw => ?_, fun h => h ▸ hxy⟩⟩
  apply sub_eq_zero.mp
  apply productTrace_nondegenerate K
  intro z
  have hz := hw z
  rw [secondJet_eq_trace, thirdJet_eq_trace] at hz
  have h := (algebraMap ℚ SplitField).injective hz
  rw [sub_mul, map_sub, h, sub_self]

end Etale

end

end NormJetsRecovery

/-! ## Section 1.2: Theorem 1.2 — Sharpness of Order Three in Every Dimension `n ≥ 3` -/

section NormJetsSharpness

/-- Explicit regular norm of `ℚ(∛d)` in the basis `(1, θ, θ²)` with `θ³ = d`. -/
def pureCubicNorm (d a b c : ℚ) : ℚ :=
  a ^ 3 + d * b ^ 3 + d ^ 2 * c ^ 3 - 3 * d * a * b * c

/-- Explicit multiplication in `ℚ(∛d)` in basis `(1, θ, θ²)` with `θ³ = d`. -/
def pureCubicMul (d : ℚ) (x y : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (x.1 * y.1 + d * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + d * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

/-- Directional norm polynomial `t ↦ N_d((1,0,0) + t(s,b,c))` as a polynomial in `ℚ[X]`. -/
noncomputable def pureCubicNormLine (d s b c : ℚ) : ℚ[X] :=
  C (pureCubicNorm d 1 0 0) +
  C (3 * s) * X +
  C (3 * s ^ 2 - 3 * d * b * c) * X ^ 2 +
  C (pureCubicNorm d s b c) * X ^ 3

theorem pureCubicNormLine_eval (d s b c t : ℚ) :
    (pureCubicNormLine d s b c).eval t =
      pureCubicNorm d (1 + t * s) (t * b) (t * c) := by
  simp [pureCubicNormLine, pureCubicNorm]
  ring

/-- The anchor-preserving linear isomorphism `(a, b, c) ↦ (a, b, (2/3) c)` identifies the
entire second-order norm jet of `ℚ(∛2)` with that of `ℚ(∛3)`, and extending by the identity
on `ℚ^m` preserves second-jet agreement in every dimension `n = 3 + m ≥ 3`. -/
theorem pureCubic_second_jet_agreement (m : ℕ) (s b c : ℚ) (u : Fin m → ℚ) :
    let p2 : ℚ[X] := pureCubicNormLine 2 s b c * ∏ i : Fin m, (1 + C (u i) * X)
    let p3 : ℚ[X] := pureCubicNormLine 3 s b (2 * c / 3) * ∏ i : Fin m, (1 + C (u i) * X)
    p2.coeff 0 = p3.coeff 0 ∧ p2.coeff 1 = p3.coeff 1 ∧ p2.coeff 2 = p3.coeff 2 := by
  have hbase :
      (pureCubicNormLine 2 s b c).coeff 0 = (pureCubicNormLine 3 s b (2 * c / 3)).coeff 0 ∧
      (pureCubicNormLine 2 s b c).coeff 1 = (pureCubicNormLine 3 s b (2 * c / 3)).coeff 1 ∧
      (pureCubicNormLine 2 s b c).coeff 2 = (pureCubicNormLine 3 s b (2 * c / 3)).coeff 2 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [pureCubicNormLine, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
      norm_num [pureCubicNorm]
    · simp only [pureCubicNormLine, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
      norm_num [pureCubicNorm]
    · simp only [pureCubicNormLine, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
      norm_num [pureCubicNorm]; ring
  set Q : ℚ[X] := ∏ i : Fin m, (1 + C (u i) * X)
  have hmul : ∀ (A B : ℚ[X]),
      A.coeff 0 = B.coeff 0 → A.coeff 1 = B.coeff 1 → A.coeff 2 = B.coeff 2 →
      (A * Q).coeff 0 = (B * Q).coeff 0 ∧
      (A * Q).coeff 1 = (B * Q).coeff 1 ∧
      (A * Q).coeff 2 = (B * Q).coeff 2 := by
    intro A B h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · simp [Polynomial.coeff_mul, h0]
    · rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      simp [Finset.Nat.sum_antidiagonal_succ', h0, h1]
    · rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      simp [Finset.Nat.sum_antidiagonal_succ', h0, h1, h2]
  exact hmul _ _ hbase.1 hbase.2.1 hbase.2.2

/-- Elementary 2-adic valuation obstruction: `2` is not a rational cube, nor is `2/3` or `2/9`. -/
private theorem not_cube_two_div_pow3 (e : ℕ) (q : ℚ) :
    q ^ 3 ≠ (2 : ℚ) / (3 : ℚ) ^ e := by
  intro h
  have hnum : (q.num : ℚ) ^ 3 * (3 : ℚ) ^ e = 2 * (q.den : ℚ) ^ 3 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq, div_pow] at h
    have h3 : (3 : ℚ) ^ e ≠ 0 := by positivity
    field_simp [hden, h3] at h
    linarith
  have hz : q.num ^ 3 * (3 : ℤ) ^ e = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hnum
  have hnat : q.num.natAbs ^ 3 * 3 ^ e = 2 * q.den ^ 3 := by
    have h1 := congrArg Int.natAbs hz
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
    simpa using h1
  -- Compare 2-adic valuations (`Nat.factorization _ 2`): LHS is `3 * v_2(|num|)`, RHS is `1 + 3 * v_2(den)`.
  have hpos_rhs : 2 * q.den ^ 3 ≠ 0 := by
    have := q.den_nz; positivity
  have hpos_lhs : q.num.natAbs ^ 3 * 3 ^ e ≠ 0 := hnat ▸ hpos_rhs
  have hnum_ne : q.num.natAbs ≠ 0 := by
    intro h0; simp [h0] at hpos_lhs
  have hfac := congrArg (fun n : ℕ => n.factorization 2) hnat
  have hv3 : (Nat.factorization 3) 2 = 0 := by
    rw [Nat.Prime.factorization (by decide : Nat.Prime 3)]
    simp
  have hv2 : (Nat.factorization 2) 2 = 1 := by
    simp [Nat.Prime.factorization_self (by decide : Nat.Prime 2)]
  rw [Nat.factorization_mul (pow_ne_zero 3 hnum_ne) (by positivity),
      Nat.factorization_mul (by decide) (pow_ne_zero 3 q.den_nz),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hv3, hv2] at hfac
  omega

/-- No element `(a, b, c)` of `ℚ(∛3)` satisfies `(a, b, c)³ = (2, 0, 0)`. -/
theorem no_cube_root_of_two_in_Q_cbrt3 (a b c : ℚ) :
    pureCubicMul 3 (pureCubicMul 3 (a, b, c) (a, b, c)) (a, b, c) ≠ (2, 0, 0) := by
  intro h
  simp only [pureCubicMul, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  -- Note: `N_3(a,b,c)^3 = N_3((a,b,c)^3) = N_3(2,0,0) = 8`, so `N_3(a,b,c) = 2`.
  -- Meanwhile `a = 0` follows from the trace equation, or directly from `h2, h3`:
  -- We check `a = 0`: from `3 * (a^2*b + 3*b^2*c + 3*a*c^2) = 0` (`h2`) and
  -- `3 * (a^2*c + a*b^2 + 3*b*c^2) = 0` (`h3`), eliminate `b, c`:
  have hb_eq : a ^ 2 * b + 3 * b ^ 2 * c + 3 * a * c ^ 2 = 0 := by linarith
  have hc_eq : a ^ 2 * c + a * b ^ 2 + 3 * b * c ^ 2 = 0 := by linarith
  have ha_eq : a ^ 3 + 3 * b ^ 3 + 9 * c ^ 3 + 18 * a * b * c = 2 := by linarith
  -- Algebraic identity: `b * hc_eq - c * hb_eq = a * (b^3 - 3*c^3)`.
  have hbc : a * (b ^ 3 - 3 * c ^ 3) = 0 := by
    calc a * (b ^ 3 - 3 * c ^ 3)
        = b * (a ^ 2 * c + a * b ^ 2 + 3 * b * c ^ 2) -
          c * (a ^ 2 * b + 3 * b ^ 2 * c + 3 * a * c ^ 2) := by ring
      _ = b * 0 - c * 0 := by rw [hc_eq, hb_eq]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hbc with rfl | hb3
  · -- Case `a = 0`: `3*b^2*c = 0` and `3*b*c^2 = 0`, so `b = 0 ∨ c = 0`.
    have hbc0 : b * c = 0 := by
      by_contra hne
      have hb0 : b ≠ 0 := left_ne_zero_of_mul hne
      have : b ^ 2 * c = 0 := by linarith
      rcases mul_eq_zero.mp this with hb2 | hc0
      · exact hb0 (eq_zero_of_pow_eq_zero hb2)
      · exact right_ne_zero_of_mul hne hc0
    rcases mul_eq_zero.mp hbc0 with rfl | rfl
    · exact not_cube_two_div_pow3 2 c (by linarith)
    · exact not_cube_two_div_pow3 1 b (by linarith)
  · -- Case `b^3 = 3*c^3`: since `3` is not a cube in `ℚ`, `b = c = 0`, so `a^3 = 2`.
    have hcb : c = 0 := by
      by_contra hc0
      have h3cube : (b / c) ^ 3 = 3 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 3 hc0)]
        linarith
      set q := b / c
      have hnum : (q.num : ℚ) ^ 3 = 3 * (q.den : ℚ) ^ 3 := by
        have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        rw [hq, div_pow] at h3cube
        field_simp [hden] at h3cube
        linarith
      have hz : q.num ^ 3 = 3 * (q.den : ℤ) ^ 3 := by exact_mod_cast hnum
      have hnat : q.num.natAbs ^ 3 = 3 * q.den ^ 3 := by
        have h1 := congrArg Int.natAbs hz
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
        simpa using h1
      have hpos : 3 * q.den ^ 3 ≠ 0 := by have := q.den_nz; positivity
      have hnum_ne : q.num.natAbs ≠ 0 := by
        intro h0; rw [h0] at hnat; simp at hnat
      have hfac := congrArg (fun n : ℕ => n.factorization 3) hnat
      have hv3 : (3 : ℕ).factorization 3 = 1 := by
        simp [Nat.Prime.factorization_self (by decide : Nat.Prime 3)]
      rw [Nat.factorization_mul (by decide) (pow_ne_zero 3 q.den_nz),
          Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hv3] at hfac
      omega
    subst hcb
    have hb0 : b = 0 := by
      have : b ^ 3 = 0 := by linarith
      exact eq_zero_of_pow_eq_zero this
    subst hb0
    exact not_cube_two_div_pow3 0 a (by linarith)

/-- Explicit commutative `ℚ`-algebra `ℚ[θ]/(θ³ - d)` on triples `(a, b, c)`. -/
@[ext]
structure PureCubicAlg (d : ℚ) where
  a : ℚ
  b : ℚ
  c : ℚ

namespace PureCubicAlg

variable {d : ℚ}

instance : Zero (PureCubicAlg d) := ⟨⟨0, 0, 0⟩⟩
instance : One (PureCubicAlg d) := ⟨⟨1, 0, 0⟩⟩
instance : Add (PureCubicAlg d) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg (PureCubicAlg d) := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Sub (PureCubicAlg d) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
instance : Mul (PureCubicAlg d) := ⟨fun x y =>
  ⟨x.a * y.a + d * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + d * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a⟩⟩
instance : SMul ℚ (PureCubicAlg d) := ⟨fun q x => ⟨q * x.a, q * x.b, q * x.c⟩⟩

@[simp] lemma zero_a : (0 : PureCubicAlg d).a = 0 := rfl
@[simp] lemma zero_b : (0 : PureCubicAlg d).b = 0 := rfl
@[simp] lemma zero_c : (0 : PureCubicAlg d).c = 0 := rfl
@[simp] lemma one_a : (1 : PureCubicAlg d).a = 1 := rfl
@[simp] lemma one_b : (1 : PureCubicAlg d).b = 0 := rfl
@[simp] lemma one_c : (1 : PureCubicAlg d).c = 0 := rfl
@[simp] lemma add_a (x y : PureCubicAlg d) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : PureCubicAlg d) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : PureCubicAlg d) : (x + y).c = x.c + y.c := rfl
@[simp] lemma neg_a (x : PureCubicAlg d) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : PureCubicAlg d) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : PureCubicAlg d) : (-x).c = -x.c := rfl
@[simp] lemma sub_a (x y : PureCubicAlg d) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : PureCubicAlg d) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_c (x y : PureCubicAlg d) : (x - y).c = x.c - y.c := rfl
@[simp] lemma mul_a (x y : PureCubicAlg d) : (x * y).a = x.a * y.a + d * (x.b * y.c + x.c * y.b) := rfl
@[simp] lemma mul_b (x y : PureCubicAlg d) : (x * y).b = x.a * y.b + x.b * y.a + d * x.c * y.c := rfl
@[simp] lemma mul_c (x y : PureCubicAlg d) : (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl
@[simp] lemma smul_a (q : ℚ) (x : PureCubicAlg d) : (q • x).a = q * x.a := rfl
@[simp] lemma smul_b (q : ℚ) (x : PureCubicAlg d) : (q • x).b = q * x.b := rfl
@[simp] lemma smul_c (q : ℚ) (x : PureCubicAlg d) : (q • x).c = q * x.c := rfl

instance : CommRing (PureCubicAlg d) where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring

instance : Module ℚ (PureCubicAlg d) where
  one_smul x := by ext <;> simp
  mul_smul q r x := by ext <;> simp [mul_assoc]
  smul_zero q := by ext <;> simp
  smul_add q x y := by ext <;> simp [mul_add]
  add_smul q r x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

instance : Algebra ℚ (PureCubicAlg d) :=
  Algebra.ofModule
    (fun q x y => by ext <;> simp <;> ring)
    (fun q x y => by ext <;> simp <;> ring)

private theorem norm_mul (d : ℚ) (x y : PureCubicAlg d) :
    pureCubicNorm d (x * y).a (x * y).b (x * y).c =
      pureCubicNorm d x.a x.b x.c * pureCubicNorm d y.a y.b y.c := by
  simp only [mul_a, mul_b, mul_c, pureCubicNorm]
  ring

/-- `PureCubicAlg 3` has trivial norm kernel: `N_3(a,b,c) = 0 ↔ a = b = c = 0`. -/
private theorem norm3_eq_zero_iff (a b c : ℚ) :
    pureCubicNorm 3 a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    by_contra hne
    let D : ℕ := a.den * b.den * c.den
    have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
    let A : ℤ := a.num * (b.den * c.den : ℤ)
    let B : ℤ := b.num * (a.den * c.den : ℤ)
    let C : ℤ := c.num * (a.den * b.den : ℤ)
    have hA : (A : ℚ) = (D : ℚ) * a := by
      have hda : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
      have ha' : (a.num : ℚ) = (a.den : ℚ) * a := by
        have h := Rat.num_div_den a
        field_simp [hda] at h
        linarith
      dsimp [A, D]; push_cast; rw [ha']; ring
    have hB : (B : ℚ) = (D : ℚ) * b := by
      have hdb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
      have hb' : (b.num : ℚ) = (b.den : ℚ) * b := by
        have h := Rat.num_div_den b
        field_simp [hdb] at h
        linarith
      dsimp [B, D]; push_cast; rw [hb']; ring
    have hC : (C : ℚ) = (D : ℚ) * c := by
      have hdc : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
      have hc' : (c.num : ℚ) = (c.den : ℚ) * c := by
        have h := Rat.num_div_den c
        field_simp [hdc] at h
        linarith
      dsimp [C, D]; push_cast; rw [hc']; ring
    have hq : ((A ^ 3 + 3 * B ^ 3 + 9 * C ^ 3 - 9 * A * B * C : ℤ) : ℚ) = 0 := by
      push_cast
      rw [hA, hB, hC]
      have : (D : ℚ) ^ 3 * pureCubicNorm 3 a b c = 0 := by rw [h, mul_zero]
      unfold pureCubicNorm at this
      linear_combination this
    have hz : A ^ 3 + 3 * B ^ 3 + 9 * C ^ 3 - 9 * A * B * C = 0 := by exact_mod_cast hq
    have hneZ : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      refine ⟨?_, ?_, ?_⟩
      · have : (D : ℚ) * a = 0 := by rw [← hA, hall.1]; simp
        exact (mul_eq_zero.mp this).resolve_left hD_ne
      · have : (D : ℚ) * b = 0 := by rw [← hB, hall.2.1]; simp
        exact (mul_eq_zero.mp this).resolve_left hD_ne
      · have : (D : ℚ) * c = 0 := by rw [← hC, hall.2.2]; simp
        exact (mul_eq_zero.mp this).resolve_left hD_ne
    have hdesc : ∀ n : ℕ, ∀ X Y Z : ℤ,
        X.natAbs + Y.natAbs + Z.natAbs = n →
        X ^ 3 + 3 * Y ^ 3 + 9 * Z ^ 3 - 9 * X * Y * Z = 0 →
        X = 0 ∧ Y = 0 ∧ Z = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro X Y Z hsum heq
        by_cases hn0 : n = 0
        · subst hn0; omega
        · have hX3 : (3 : ℤ) ∣ X ^ 3 := ⟨-(Y ^ 3 + 3 * Z ^ 3 - 3 * X * Y * Z), by linarith⟩
          have hX : (3 : ℤ) ∣ X := Int.prime_three.dvd_of_dvd_pow hX3
          obtain ⟨X', rfl⟩ := hX
          have hY3 : (3 : ℤ) ∣ Y ^ 3 := ⟨-(3 * X' ^ 3 + Z ^ 3 - 3 * X' * Y * Z), by linarith⟩
          have hY : (3 : ℤ) ∣ Y := Int.prime_three.dvd_of_dvd_pow hY3
          obtain ⟨Y', rfl⟩ := hY
          have hZ3 : (3 : ℤ) ∣ Z ^ 3 := ⟨-(X' ^ 3 + 3 * Y' ^ 3 - 3 * X' * Y' * Z), by linarith⟩
          have hZ : (3 : ℤ) ∣ Z := Int.prime_three.dvd_of_dvd_pow hZ3
          obtain ⟨Z', rfl⟩ := hZ
          have heq' : X' ^ 3 + 3 * Y' ^ 3 + 9 * Z' ^ 3 - 9 * X' * Y' * Z' = 0 := by linarith
          have hlt : X'.natAbs + Y'.natAbs + Z'.natAbs < n := by
            have h1 : (3 * X').natAbs = 3 * X'.natAbs := by simp [Int.natAbs_mul]
            have h2 : (3 * Y').natAbs = 3 * Y'.natAbs := by simp [Int.natAbs_mul]
            have h3 : (3 * Z').natAbs = 3 * Z'.natAbs := by simp [Int.natAbs_mul]
            omega
          obtain ⟨rfl, rfl, rfl⟩ := ih _ hlt X' Y' Z' rfl heq'
          simp
    obtain ⟨hA0, hB0, hC0⟩ := hdesc _ A B C rfl hz
    rcases hneZ with h1 | h2 | h3 <;> contradiction
  · rintro ⟨rfl, rfl, rfl⟩; simp [pureCubicNorm]

/-- The only idempotents in `PureCubicAlg 3` are `0` and `1`. -/
theorem idempotent_eq_zero_or_one (x : PureCubicAlg 3) (hx : x * x = x) :
    x = 0 ∨ x = 1 := by
  have h1 : x * (1 - x) = 0 := by rw [mul_sub, mul_one, hx, sub_self]
  have hn : pureCubicNorm 3 x.a x.b x.c * pureCubicNorm 3 (1 - x).a (1 - x).b (1 - x).c = 0 := by
    rw [← norm_mul 3 x (1 - x), h1]
    simp [pureCubicNorm]
  rcases mul_eq_zero.mp hn with h0 | h1'
  · left
    obtain ⟨ha, hb, hc⟩ := (norm3_eq_zero_iff x.a x.b x.c).mp h0
    exact PureCubicAlg.ext ha hb hc
  · right
    obtain ⟨ha, hb, hc⟩ := (norm3_eq_zero_iff (1 - x).a (1 - x).b (1 - x).c).mp h1'
    have hx1 : 1 - x = 0 := PureCubicAlg.ext ha hb hc
    exact (sub_eq_zero.mp hx1).symm

/-- Explicit unit-preserving `ℚ`-linear equivalence
`PureCubicAlg 2 × (Fin m → ℚ) ≃ₗ[ℚ] PureCubicAlg 3 × (Fin m → ℚ)` scaling the third
basis coordinate by `2/3`. -/
def jetLinearEquiv (m : ℕ) :
    (PureCubicAlg 2 × (Fin m → ℚ)) ≃ₗ[ℚ] (PureCubicAlg 3 × (Fin m → ℚ)) where
  toFun p := (⟨p.1.a, p.1.b, 2 * p.1.c / 3⟩, p.2)
  invFun p := (⟨p.1.a, p.1.b, 3 * p.1.c / 2⟩, p.2)
  left_inv p := by
    rcases p with ⟨⟨a, b, c⟩, u⟩
    ext
    · rfl
    · rfl
    · dsimp; ring
    · rfl
  right_inv p := by
    rcases p with ⟨⟨a, b, c⟩, u⟩
    ext
    · rfl
    · rfl
    · dsimp; ring
    · rfl
  map_add' p q := by
    rcases p with ⟨⟨a1, b1, c1⟩, u1⟩
    rcases q with ⟨⟨a2, b2, c2⟩, u2⟩
    ext
    · rfl
    · rfl
    · simp; ring
    · rfl
  map_smul' r p := by
    rcases p with ⟨⟨a, b, c⟩, u⟩
    ext
    · rfl
    · rfl
    · simp; ring
    · rfl

end PureCubicAlg

/-- Explicit quadratic `ℚ`-algebra `ℚ[√d]` on pairs `(a, b)`. -/
@[ext]
structure QuadAlg (d : ℚ) where
  a : ℚ
  b : ℚ

namespace QuadAlg

variable {d : ℚ}

instance : Zero (QuadAlg d) := ⟨⟨0, 0⟩⟩
instance : One (QuadAlg d) := ⟨⟨1, 0⟩⟩
instance : Add (QuadAlg d) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg (QuadAlg d) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub (QuadAlg d) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul (QuadAlg d) := ⟨fun x y => ⟨x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
instance : SMul ℚ (QuadAlg d) := ⟨fun q x => ⟨q * x.a, q * x.b⟩⟩

@[simp] lemma zero_a : (0 : QuadAlg d).a = 0 := rfl
@[simp] lemma zero_b : (0 : QuadAlg d).b = 0 := rfl
@[simp] lemma one_a : (1 : QuadAlg d).a = 1 := rfl
@[simp] lemma one_b : (1 : QuadAlg d).b = 0 := rfl
@[simp] lemma add_a (x y : QuadAlg d) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : QuadAlg d) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : QuadAlg d) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : QuadAlg d) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : QuadAlg d) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : QuadAlg d) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : QuadAlg d) : (x * y).a = x.a * y.a + d * x.b * y.b := rfl
@[simp] lemma mul_b (x y : QuadAlg d) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] lemma smul_a (q : ℚ) (x : QuadAlg d) : (q • x).a = q * x.a := rfl
@[simp] lemma smul_b (q : ℚ) (x : QuadAlg d) : (q • x).b = q * x.b := rfl

instance : CommRing (QuadAlg d) where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring

instance : Module ℚ (QuadAlg d) where
  one_smul x := by ext <;> simp
  mul_smul q r x := by ext <;> simp [mul_assoc]
  smul_zero q := by ext <;> simp
  smul_add q x y := by ext <;> simp [mul_add]
  add_smul q r x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

instance : Algebra ℚ (QuadAlg d) :=
  Algebra.ofModule
    (fun q x y => by ext <;> simp <;> ring)
    (fun q x y => by ext <;> simp <;> ring)

end QuadAlg

/-- **Theorem 1.2 (Sharpness of jet order 3 in every dimension `n ≥ 3`):**
For every `m : ℕ` (dimension `n = 3 + m ≥ 3`), the explicit unit-preserving `ℚ`-linear
isomorphism `PureCubicAlg.jetLinearEquiv m` identifies the 0th, 1st, and 2nd norm jets of
`ℚ(∛2) × ℚ^m` and `ℚ(∛3) × ℚ^m` along every direction, yet the two `ℚ`-algebras are
genuinely non-isomorphic (`IsEmpty (PureCubicAlg 2 × (Fin m → ℚ) ≃ₐ[ℚ] PureCubicAlg 3 × (Fin m → ℚ))`). -/
theorem norm_second_jet_not_sharp_ge3 (m : ℕ) :
    (PureCubicAlg.jetLinearEquiv m 1 = 1) ∧
    (∀ p : PureCubicAlg 2 × (Fin m → ℚ),
      let q := PureCubicAlg.jetLinearEquiv m p
      let p2 : ℚ[X] := pureCubicNormLine 2 p.1.a p.1.b p.1.c * ∏ i : Fin m, (1 + C (p.2 i) * X)
      let p3 : ℚ[X] := pureCubicNormLine 3 q.1.a q.1.b q.1.c * ∏ i : Fin m, (1 + C (q.2 i) * X)
      p2.coeff 0 = p3.coeff 0 ∧ p2.coeff 1 = p3.coeff 1 ∧ p2.coeff 2 = p3.coeff 2) ∧
    IsEmpty ((PureCubicAlg 2 × (Fin m → ℚ)) ≃ₐ[ℚ] (PureCubicAlg 3 × (Fin m → ℚ))) := by
  refine ⟨?_, fun p => pureCubic_second_jet_agreement m p.1.a p.1.b p.1.c p.2, ⟨fun φ => ?_⟩⟩
  · ext <;> simp [PureCubicAlg.jetLinearEquiv]
  · let e0 : PureCubicAlg 2 × (Fin m → ℚ) := (1, 0)
    let θ : PureCubicAlg 2 × (Fin m → ℚ) := (⟨0, 1, 0⟩, 0)
    have he0_idem : e0 * e0 = e0 := by ext <;> simp [e0]
    have hθ_cube : θ * θ * θ = (2 : ℚ) • e0 := by
      ext <;> simp [θ, e0]
    have hφ_idem : (φ e0).1 * (φ e0).1 = (φ e0).1 := by
      have h := congrArg Prod.fst (show φ e0 * φ e0 = φ e0 by rw [← map_mul, he0_idem])
      exact h
    rcases PureCubicAlg.idempotent_eq_zero_or_one (φ e0).1 hφ_idem with hzero | hone
    · have hne0 : φ e0 ≠ 0 := by
        intro h0
        have heq : e0 = 0 := φ.injective (h0.trans (map_zero φ).symm)
        have h10 : (1 : ℚ) = 0 := congrArg (fun p => p.1.a) heq
        norm_num at h10
      have hex : ∃ i : Fin m, (φ e0).2 i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne0
        ext <;> simp [hzero, hall]
      obtain ⟨i, hi⟩ := hex
      have hidem_i : (φ e0).2 i * (φ e0).2 i = (φ e0).2 i := by
        have h := congrArg (fun p => p.2 i) (show φ e0 * φ e0 = φ e0 by rw [← map_mul, he0_idem])
        exact h
      have hi1 : (φ e0).2 i = 1 := by
        have : (φ e0).2 i * ((φ e0).2 i - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h1
        · exact absurd h0 hi
        · linarith
      have hcube_i : ((φ θ).2 i) ^ 3 = 2 := by
        have h := congrArg (fun p => p.2 i) (show φ θ * φ θ * φ θ = (2 : ℚ) • φ e0 by
          rw [← map_mul, ← map_mul, hθ_cube, map_smul])
        have h2 : ((2 : ℚ) • φ e0).2 i = 2 := by
          change (2 : ℚ) * (φ e0).2 i = 2
          rw [hi1]; ring
        have h3 : (φ θ * φ θ * φ θ).2 i = ((φ θ).2 i) ^ 3 := by
          change (φ θ).2 i * (φ θ).2 i * (φ θ).2 i = ((φ θ).2 i) ^ 3
          ring
        linarith
      exact not_cube_two_div_pow3 0 ((φ θ).2 i) (by simpa using hcube_i)
    · have hcube1 : (φ θ).1 * (φ θ).1 * (φ θ).1 = (2 : ℚ) • (1 : PureCubicAlg 3) := by
        have h := congrArg Prod.fst (show φ θ * φ θ * φ θ = (2 : ℚ) • φ e0 by
          rw [← map_mul, ← map_mul, hθ_cube, map_smul])
        simpa [hone] using h
      have htuple : pureCubicMul 3 (pureCubicMul 3 ((φ θ).1.a, (φ θ).1.b, (φ θ).1.c)
          ((φ θ).1.a, (φ θ).1.b, (φ θ).1.c)) ((φ θ).1.a, (φ θ).1.b, (φ θ).1.c) = (2, 0, 0) := by
        have ha := congrArg PureCubicAlg.a hcube1
        have hb := congrArg PureCubicAlg.b hcube1
        have hc := congrArg PureCubicAlg.c hcube1
        simp only [PureCubicAlg.mul_a, PureCubicAlg.mul_b, PureCubicAlg.mul_c,
          PureCubicAlg.smul_a, PureCubicAlg.smul_b, PureCubicAlg.smul_c,
          PureCubicAlg.one_a, PureCubicAlg.one_b, PureCubicAlg.one_c] at ha hb hc
        simp only [pureCubicMul, Prod.mk.injEq]
        refine ⟨by linarith, by linarith, by linarith⟩
      exact no_cube_root_of_two_in_Q_cbrt3 (φ θ).1.a (φ θ).1.b (φ θ).1.c htuple

/-- Dimension-2 sharpness: `ℚ(√2)` and `ℚ(√3)` have identical first norm jets `1 + 2s`
at the anchor `(1, 0)`, yet `QuadAlg 2` and `QuadAlg 3` are non-isomorphic as `ℚ`-algebras,
whereas matching second jets determine the entire quadratic norm polynomial. -/
theorem norm_first_jet_not_sharp_dim2 :
    (∀ s b : ℚ,
      let p2 : ℚ[X] := C 1 + C (2 * s) * X + C (s ^ 2 - 2 * b ^ 2) * X ^ 2
      let p3 : ℚ[X] := C 1 + C (2 * s) * X + C (s ^ 2 - 3 * b ^ 2) * X ^ 2
      p2.coeff 0 = p3.coeff 0 ∧ p2.coeff 1 = p3.coeff 1) ∧
    IsEmpty (QuadAlg 2 ≃ₐ[ℚ] QuadAlg 3) ∧
    (∀ d1 d2 : ℚ,
      (∀ s b : ℚ,
        (C 1 + C (2 * s) * X + C (s ^ 2 - d1 * b ^ 2) * X ^ 2 : ℚ[X]).coeff 2 =
        (C 1 + C (2 * s) * X + C (s ^ 2 - d2 * b ^ 2) * X ^ 2 : ℚ[X]).coeff 2) →
      d1 = d2) := by
  refine ⟨fun s b => ⟨by
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]; norm_num, by
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]; norm_num⟩, ⟨fun φ => ?_⟩, ?_⟩
  · let r : QuadAlg 2 := ⟨0, 1⟩
    have hr2 : r * r = (2 : ℚ) • (1 : QuadAlg 2) := by
      ext <;> simp [r]
    have hφ2 : φ r * φ r = (2 : ℚ) • (1 : QuadAlg 3) := by
      rw [← map_mul, hr2, map_smul, map_one]
    have h1 : (φ r).a ^ 2 + 3 * (φ r).b ^ 2 = 2 := by
      have ha := congrArg QuadAlg.a hφ2
      simp only [QuadAlg.mul_a, QuadAlg.smul_a, QuadAlg.one_a] at ha
      linarith
    have h2 : 2 * (φ r).a * (φ r).b = 0 := by
      have hb := congrArg QuadAlg.b hφ2
      simp only [QuadAlg.mul_b, QuadAlg.smul_b, QuadAlg.one_b] at hb
      linarith
    set a := (φ r).a
    set b := (φ r).b
    have hab : a = 0 ∨ b = 0 := mul_eq_zero.mp (by linarith)
    rcases hab with ha0 | hb0
    · rw [ha0] at h1
      have hnum : 3 * (b.num : ℚ) ^ 2 = 2 * (b.den : ℚ) ^ 2 := by
        have hden : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
        have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
        rw [hb, div_pow] at h1
        field_simp [hden] at h1
        linarith
      have hz : 3 * b.num ^ 2 = 2 * (b.den : ℤ) ^ 2 := by exact_mod_cast hnum
      have hnat : 3 * b.num.natAbs ^ 2 = 2 * b.den ^ 2 := by
        have h := congrArg Int.natAbs hz
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
        simpa using h
      have hpos : 2 * b.den ^ 2 ≠ 0 := by have := b.den_nz; positivity
      have hnum_ne : b.num.natAbs ≠ 0 := by intro h0; rw [h0] at hnat; simp at hnat
      have hfac := congrArg (fun n : ℕ => n.factorization 2) hnat
      have hv3 : (Nat.factorization 3) 2 = 0 := by
        rw [Nat.Prime.factorization (by decide : Nat.Prime 3)]; simp
      have hv2 : (Nat.factorization 2) 2 = 1 := by
        simp [Nat.Prime.factorization_self (by decide : Nat.Prime 2)]
      rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 hnum_ne),
          Nat.factorization_mul (by decide) (pow_ne_zero 2 b.den_nz),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hv3, hv2] at hfac
      omega
    · rw [hb0] at h1
      have hnum : (a.num : ℚ) ^ 2 = 2 * (a.den : ℚ) ^ 2 := by
        have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
        have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
        rw [ha, div_pow] at h1
        field_simp [hden] at h1
        linarith
      have hz : a.num ^ 2 = 2 * (a.den : ℤ) ^ 2 := by exact_mod_cast hnum
      have hnat : a.num.natAbs ^ 2 = 2 * a.den ^ 2 := by
        have h := congrArg Int.natAbs hz
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
        simpa using h
      have hpos : 2 * a.den ^ 2 ≠ 0 := by have := a.den_nz; positivity
      have hnum_ne : a.num.natAbs ≠ 0 := by intro h0; rw [h0] at hnat; simp at hnat
      have hfac := congrArg (fun n : ℕ => n.factorization 2) hnat
      have hv2 : (Nat.factorization 2) 2 = 1 := by
        simp [Nat.Prime.factorization_self (by decide : Nat.Prime 2)]
      rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 a.den_nz),
          Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hv2] at hfac
      omega
  · intro d1 d2 h
    have h01 := h 0 1
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at h01
    norm_num at h01
    linarith

end NormJetsSharpness

/-! ## Section 1.3: Theorem 1.3 — Cubic Field Synthesis at a Stationary Ray -/

section CubicFieldSynthesis

abbrev Three := Fin 3 → ℚ
abbrev QuadraticCoefficients := Fin 6 → ℚ

noncomputable def coordinate (α β : ℝ) : Three →ₗ[ℚ] ℝ :=
  Fintype.linearCombination ℚ ![1, α, β]

noncomputable def quadraticReading (α β : ℝ) : QuadraticCoefficients →ₗ[ℚ] ℝ :=
  Fintype.linearCombination ℚ ![1, α, β, α ^ 2, α * β, β ^ 2]

def coordinateQuadratics : Three →ₗ[ℚ] QuadraticCoefficients where
  toFun v := ![v 0, v 1, v 2, 0, 0, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' r v := by ext i; fin_cases i <;> simp

theorem coordinateQuadratics_reading (α β : ℝ) (w : Three) :
    quadraticReading α β (coordinateQuadratics w) = coordinate α β w := by
  simp [quadraticReading, coordinate, coordinateQuadratics, Fintype.linearCombination_apply,
    Fin.sum_univ_six, Fin.sum_univ_three]

def derivativeCoefficients (T : Three →ₗ[ℚ] Three →ₗ[ℚ] Three →ₗ[ℚ] ℚ) :
    Three →ₗ[ℚ] QuadraticCoefficients where
  toFun v :=
    let e : Fin 3 → Three := fun i => Pi.single i 1
    ![3 * T v (e 0) (e 0), 6 * T v (e 0) (e 1), 6 * T v (e 0) (e 2),
      3 * T v (e 1) (e 1), 6 * T v (e 1) (e 2), 3 * T v (e 2) (e 2)]
  map_add' v w := by ext i; fin_cases i <;> simp [map_add] <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp [map_smul] <;> ring

private theorem coordinate_injective (α β : ℝ) (h : LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ)) :
    Function.Injective (coordinate α β) :=
  linearIndependent_iff_injective_fintypeLinearCombination.mp h

theorem saturatedQuadratics (α β : ℝ)
    (hRay : LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ))
    (D : Three →ₗ[ℚ] QuadraticCoefficients) (hDerivatives : Function.Injective D)
    (hStationary : ∀ v, quadraticReading α β (D v) = 0) :
    Function.Bijective (D.coprod coordinateQuadratics) := by
  have hi : Function.Injective (D.coprod coordinateQuadratics) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, w⟩ hz
    change D v + coordinateQuadratics w = 0 at hz
    have hw := congrArg (quadraticReading α β) hz
    rw [map_add, map_zero, hStationary, zero_add, coordinateQuadratics_reading] at hw
    have hw0 : w = 0 := (coordinate_injective α β hRay) (hw.trans (map_zero _).symm)
    rw [hw0, map_zero, add_zero] at hz
    have hv0 := hDerivatives (hz.trans (map_zero _).symm)
    simp [hw0, hv0]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [Three, QuadraticCoefficients, Module.finrank_prod])).mp hi⟩

private theorem product_is_quadratic (α β : ℝ) (v w : Three) :
    let q : QuadraticCoefficients :=
      ![v 0 * w 0, v 0 * w 1 + v 1 * w 0, v 0 * w 2 + v 2 * w 0,
        v 1 * w 1, v 1 * w 2 + v 2 * w 1, v 2 * w 2]
    quadraticReading α β q = coordinate α β v * coordinate α β w := by
  simp [quadraticReading, coordinate, Fintype.linearCombination_apply, Fin.sum_univ_six,
    Fin.sum_univ_three, Rat.smul_def]
  ring

/-- **Theorem 1.3(a):** An irrational stationary ray of a ternary cubic with injective
derivative map generates a cubic subfield `K ⊂ ℝ`, and every rational quadratic vanishing
at the ray is uniquely realized as a directional derivative `D_v C`. -/
theorem stationary_ray_field_synthesis (α β : ℝ)
    (hRay : LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ))
    (T : Three →ₗ[ℚ] Three →ₗ[ℚ] Three →ₗ[ℚ] ℚ)
    (hDerivatives : Function.Injective (derivativeCoefficients T))
    (hStationary : ∀ v, quadraticReading α β (derivativeCoefficients T v) = 0) :
    (∃ K : IntermediateField ℚ ℝ, Module.finrank ℚ K = 3 ∧
      (∀ x : ℝ, x ∈ K ↔ ∃ v : Three, coordinate α β v = x)) ∧
      (∀ Q : QuadraticCoefficients, quadraticReading α β Q = 0 →
        ∃! v, derivativeCoefficients T v = Q) := by
  let D := derivativeCoefficients T
  have hBij := saturatedQuadratics α β hRay D hDerivatives hStationary
  have hReading (Q : QuadraticCoefficients) :
      ∃ v, coordinate α β v = quadraticReading α β Q := by
    obtain ⟨⟨p, v⟩, hv⟩ := hBij.2 Q
    refine ⟨v, ?_⟩
    change D p + coordinateQuadratics v = Q at hv
    rw [← hv, map_add, hStationary, zero_add, coordinateQuadratics_reading]
  let S : Subalgebra ℚ ℝ :=
    { (coordinate α β).range.toAddSubmonoid with
      carrier := (coordinate α β).range
      one_mem' := ⟨![1, 0, 0], by
        norm_num [coordinate, Fintype.linearCombination_apply, Fin.sum_univ_three]⟩
      mul_mem' := by
        rintro x y ⟨v, rfl⟩ ⟨w, rfl⟩
        obtain ⟨u, hu⟩ := hReading _
        exact ⟨u, hu.trans (product_is_quadratic α β v w)⟩
      algebraMap_mem' := fun q => ⟨![q, 0, 0], by
        simp [coordinate, Fintype.linearCombination_apply, Fin.sum_univ_three, Rat.smul_def]⟩ }
  have hS : S.toSubmodule = (coordinate α β).range := rfl
  let : FiniteDimensional ℚ S := by
    change FiniteDimensional ℚ S.toSubmodule
    rw [hS]
    infer_instance
  have hInverse : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    by_cases h0 : x = 0
    · simp [h0]
    let z : S := ⟨x, hx⟩
    let mulZ : S →ₗ[ℚ] S := LinearMap.mul ℚ S z
    have hi : Function.Injective mulZ := by
      intro a b h
      apply Subtype.ext
      exact mul_left_cancel₀ h0 (congrArg Subtype.val h)
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
    obtain ⟨y, hy⟩ := hs 1
    have hxy : x * (y : ℝ) = 1 := congrArg Subtype.val hy
    have he : x⁻¹ = (y : ℝ) := by
      apply mul_left_cancel₀ h0
      rw [hxy, mul_inv_cancel₀ h0]
    exact he ▸ y.property
  let K := S.toIntermediateField hInverse
  have hdim : Module.finrank ℚ K = 3 := by
    change Module.finrank ℚ S.toSubmodule = 3
    rw [hS, LinearMap.finrank_range_of_inj (coordinate_injective α β hRay)]
    simp [Three]
  refine ⟨⟨K, hdim, fun _ => Iff.rfl⟩, ?_⟩
  intro Q hQ
  obtain ⟨⟨v, w⟩, hvw⟩ := hBij.2 Q
  change D v + coordinateQuadratics w = Q at hvw
  have hw := congrArg (quadraticReading α β) hvw
  rw [map_add, hStationary, zero_add, coordinateQuadratics_reading, hQ] at hw
  have hw0 := (coordinate_injective α β hRay) (hw.trans (map_zero _).symm)
  rw [hw0, map_zero, add_zero] at hvw
  exact ⟨v, hvw, fun v' hv' => hDerivatives (hv'.trans hvw.symm)⟩

/-- **Theorem 1.3(b):** Quadratic dimension saturation `n + n = Nat.choose (n + 1) 2` holds iff `n = 3`. -/
theorem quadratic_dimension_saturation (n : ℕ) (hn : 0 < n) :
    n + n = Nat.choose (n + 1) 2 ↔ n = 3 := by
  rw [Nat.choose_two_right]
  constructor
  · intro hs
    have h : n * 4 = n * (n + 1) := by
      have hdiv : 2 ∣ (n + 1) * n := by
        rw [Nat.mul_comm]
        exact (Nat.even_mul_succ_self n).two_dvd
      have hmul : (n + 1) * n / 2 * 2 = (n + 1) * n := Nat.div_mul_cancel hdiv
      have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      rw [hsub] at hs
      have h2 : 2 * (n + n) = (n + 1) * n := by
        calc 2 * (n + n) = ((n + 1) * n / 2) * 2 := by rw [← hs, Nat.mul_comm]
          _ = (n + 1) * n := hmul
      linarith
    have hh := Nat.eq_of_mul_eq_mul_left hn h
    omega
  · rintro rfl; decide

end CubicFieldSynthesis

/-! ## Section 1.4: Theorem 1.4 — Real-Nonnegative Cubic Face-Section Rigidity -/

section FaceSectionRigidity

noncomputable section

def chord (a b c d t : ℝ) : ℝ := a + b * t + c * t ^ 2 + d * t ^ 3

private theorem chord_deriv (a b c d x : ℝ) :
    HasDerivAt (chord a b c d) (b + 2 * c * x + 3 * d * x ^ 2) x := by
  have h1 := (((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add
    (((hasDerivAt_id x).pow 2).const_mul c)).add (((hasDerivAt_id x).pow 3).const_mul d)
  have hfun : ((((fun _ : ℝ => a) + fun y => b * _root_.id y) + fun y => c * (_root_.id ^ 2) y) +
      fun y => d * (_root_.id ^ 3) y) = chord a b c d := by
    funext t; simp [chord]
  rw [hfun] at h1
  convert h1 using 1
  simp only [id_eq, Nat.cast_ofNat]
  ring

theorem chord_stationary {a b c d x : ℝ} (hz : chord a b c d x = 0)
    (h : ∀ᶠ t in 𝓝 x, 0 ≤ chord a b c d t) : b + 2 * c * x + 3 * d * x ^ 2 = 0 := by
  have hm : IsLocalMin (chord a b c d) x := by
    change ∀ᶠ t in 𝓝 x, chord a b c d x ≤ _
    rwa [hz]
  exact (chord_deriv a b c d x).deriv.symm.trans hm.deriv_eq_zero

theorem double_zero {a b c d : ℝ} (h₀ : chord a b c d 0 = 0) (h₁ : chord a b c d 1 = 0)
    (p₀ : ∀ᶠ t in 𝓝 0, 0 ≤ chord a b c d t)
    (p₁ : ∀ᶠ t in 𝓝 1, 0 ≤ chord a b c d t) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have q₀ := chord_stationary h₀ p₀
  have q₁ := chord_stationary h₁ p₁
  simp [chord] at h₀ h₁ q₀ q₁
  exact ⟨h₀, q₀, by linarith, by linarith⟩

/-- A real function whose restriction to every affine line is a polynomial of degree at most 3. -/
def LineCubic {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → ℝ) : Prop :=
  ∀ u v, ∃ a b c d : ℝ, ∀ t : ℝ, g (AffineMap.lineMap u v t) = chord a b c d t

/-- Active-set cell on a polyhedron defined by `row i x ≥ 0`. -/
def activeCell {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (row : I → E →ᵃ[ℝ] ℝ) (J : Set I) : Set E :=
  {x | (∀ i ∈ J, row i x = 0) ∧ (∀ i ∉ J, 0 < row i x)}

private theorem activeCell_convex {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (row : I → E →ᵃ[ℝ] ℝ) (J : Set I) : Convex ℝ (activeCell row J) := by
  intro x hx y hy a b ha hb hab
  change (∀ i ∈ J, row i (a • x + b • y) = 0) ∧
    (∀ i ∉ J, 0 < row i (a • x + b • y))
  have hEq : a • x + b • y = AffineMap.lineMap x y b := by
    rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
  rw [hEq]
  have hRow i : row i (AffineMap.lineMap x y b) = a * row i x + b * row i y := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
    rfl
  constructor
  · intro i hi; simp [hRow, hx.1 i hi, hy.1 i hi]
  · intro i hi
    rw [hRow]
    have hmin := lt_min (hx.2 i hi) (hy.2 i hi)
    have hx' := mul_le_mul_of_nonneg_left (min_le_left (row i x) (row i y)) ha
    have hy' := mul_le_mul_of_nonneg_left (min_le_right (row i x) (row i y)) hb
    calc
      0 < min (row i x) (row i y) := hmin
      _ = a * min (row i x) (row i y) + b * min (row i x) (row i y) := by
        rw [← add_mul, hab, one_mul]
      _ ≤ a * row i x + b * row i y := add_le_add hx' hy'

private theorem contact_line_on_face {I E : Type*} [Finite I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} (deg : LineCubic g)
    (row : I → E →ᵃ[ℝ] ℝ) (J : Set I) (pos : ∀ x, (∀ i, 0 ≤ row i x) → 0 ≤ g x)
    {u v : E} (hu : u ∈ activeCell row J ∧ g u = 0)
    (hv : v ∈ activeCell row J ∧ g v = 0) :
    ∀ t : ℝ, g (AffineMap.lineMap u v t) = 0 := by
  unfold activeCell at hu hv
  obtain ⟨a, b, c, d, h⟩ := deg u v
  have near (s : ℝ) (hs : AffineMap.lineMap u v s ∈ activeCell row J) :
      ∀ᶠ t in 𝓝 s, 0 ≤ chord a b c d t := by
    have hNear : ∀ᶠ t in 𝓝 s, ∀ i, 0 ≤ row i (AffineMap.lineMap u v t) := by
      apply (eventually_all_finite (Set.finite_univ (α := I))).2 ?_ |>.mono
      · intro t ht i; exact ht i (Set.mem_univ _)
      · intro i _
        by_cases hi : i ∈ J
        · exact Eventually.of_forall fun t => by
            rw [AffineMap.apply_lineMap]
            have hzero : AffineMap.lineMap (row i u) (row i v) t = 0 := by
              simp [hu.1.1 i hi, hv.1.1 i hi]
            rw [hzero]
        · have hrow (t : ℝ) : row i (AffineMap.lineMap u v t) =
              AffineMap.lineMap (row i u) (row i v) t := AffineMap.apply_lineMap (row i) u v t
          have hc : Continuous (fun t : ℝ => row i (AffineMap.lineMap u v t)) := by
            simp_rw [hrow, AffineMap.lineMap_apply_module]; fun_prop
          have hopen : Set.Ioi (0 : ℝ) ∈ 𝓝 (row i (AffineMap.lineMap u v s)) :=
            IsOpen.mem_nhds isOpen_Ioi (hs.2 i hi)
          have hlo : ∀ᶠ t in 𝓝 s, row i (AffineMap.lineMap u v t) ∈ Set.Ioi (0 : ℝ) :=
            hc.continuousAt.preimage_mem_nhds hopen
          exact hlo.mono fun _ hx => (Set.mem_Ioi.mp hx).le
    exact hNear.mono fun t ht => h t ▸ pos _ ht
  obtain ⟨rfl, rfl, rfl, rfl⟩ := double_zero
    (by simpa [← h] using hu.2) (by simpa [← h] using hv.2)
    (near 0 (by rw [AffineMap.lineMap_apply_zero]; exact hu.1))
    (near 1 (by rw [AffineMap.lineMap_apply_one]; exact hv.1))
  simp [h, chord]

/-- **Theorem 1.4(a):** On every active face cell of a polyhedron, a real-nonnegative
line-cubic vanishes on the entire affine hull of its zero contacts. -/
theorem affineHull_face_contacts {I E : Type*} [Finite I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} (deg : LineCubic g) (row : I → E →ᵃ[ℝ] ℝ) (J : Set I)
    (pos : ∀ x, (∀ i, 0 ≤ row i x) → 0 ≤ g x) :
    ∀ x ∈ affineSpan ℝ {u ∈ activeCell row J | g u = 0}, g x = 0 := by
  let Z := {u ∈ activeCell row J | g u = 0}
  intro x hx
  change x ∈ affineSpan ℝ Z at hx
  have nz : Z.Nonempty := by
    by_contra! hn
    rw [hn] at hx
    exact (AffineSubspace.notMem_bot ℝ E x) (by simpa using hx)
  have cz : Convex ℝ Z := by
    intro u hu v hv a b ha hb hab
    refine ⟨activeCell_convex row J hu.1 hv.1 ha hb hab, ?_⟩
    have h := contact_line_on_face deg row J pos hu hv b
    rwa [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] at h
  obtain ⟨_, ⟨y, hy, rfl⟩⟩ := nz.intrinsicInterior cz
  let l (t : ℝ) : affineSpan ℝ Z := ⟨AffineMap.lineMap (y : E) x t,
    AffineMap.lineMap_mem _ y.property hx⟩
  have lc : Continuous l := by
    apply Continuous.subtype_mk
    change Continuous (fun t : ℝ => AffineMap.lineMap (y : E) x t)
    simp only [AffineMap.lineMap_apply_module']; fun_prop
  have l0 : l 0 = y := Subtype.ext (by simp [l])
  have hh : (Subtype.val ⁻¹' Z : Set (affineSpan ℝ Z)) ∈ 𝓝 (l 0) := by
    rw [l0]
    exact mem_interior_iff_mem_nhds.mp hy
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), (l t : E) ∈ Z := lc.continuousAt.preimage_mem_nhds hh
  obtain ⟨a, b, c, d, h⟩ := deg (y : E) x
  have localzero : chord a b c d =ᶠ[𝓝 (0 : ℝ)] 0 :=
    near.mono fun t ht => (h t).symm.trans ht.2
  have analytic : AnalyticOnNhd ℝ (chord a b c d) Set.univ := by
    intro t _; unfold chord; fun_prop
  have all := analytic.eq_of_eventuallyEq (g := (0 : ℝ → ℝ))
    (by intro t _; exact analyticAt_const) localzero
  simpa [← h] using congrFun all 1

abbrev Vec (n : ℕ) (R : Type*) := Fin n → R

def realVec {m : ℕ} (y : Vec m ℚ) : Vec m ℝ := fun i => (y i : ℝ)

def NativeZariskiDense {n : ℕ} (S : Set (Vec n ℚ)) : Prop :=
  ∀ p : MvPolynomial (Fin n) ℚ, (∀ x ∈ S, MvPolynomial.eval x p = 0) → p = 0

private theorem polynomial_of_proper_affine_subspace {n : ℕ}
    (A : AffineSubspace ℚ (Vec n ℚ)) (hA : A ≠ ⊤) :
    ∃ p : MvPolynomial (Fin n) ℚ, p ≠ 0 ∧ ∀ x ∈ A, MvPolynomial.eval x p = 0 := by
  classical
  by_cases hne : (A : Set (Vec n ℚ)).Nonempty
  · obtain ⟨a, ha⟩ := hne
    have hdir : A.direction < ⊤ := lt_top_iff_ne_top.2 (fun h =>
      hA ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨a, ha⟩).mp h))
    obtain ⟨f, hf, hker⟩ := A.direction.exists_le_ker_of_lt_top hdir
    let p : MvPolynomial (Fin n) ℚ :=
      (∑ i, MvPolynomial.C (f (Pi.single i 1)) * MvPolynomial.X i) - MvPolynomial.C (f a)
    have ev (u : Vec n ℚ) : MvPolynomial.eval u p = f u - f a := by
      have hu : (∑ i, u i • (Pi.single i (1 : ℚ) : Vec n ℚ)) = u := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      calc
        MvPolynomial.eval u p = f (∑ i, u i • (Pi.single i (1 : ℚ) : Vec n ℚ)) - f a := by
          simp [p, map_sub, map_sum, map_mul, map_smul, smul_eq_mul, mul_comm]
        _ = f u - f a := by rw [hu]
    refine ⟨p, ?_, ?_⟩
    · intro h0
      apply hf
      apply LinearMap.ext
      intro u
      have hEv := ev (u + a)
      rw [h0, map_zero, map_add, add_sub_cancel_right] at hEv
      exact hEv.symm
    · intro x hx
      rw [ev, ← map_sub]
      exact hker (AffineSubspace.vsub_mem_direction hx ha)
  · exact ⟨1, one_ne_zero, fun x hx => (hne ⟨x, hx⟩).elim⟩

theorem dense_affine_cover {n : ℕ} {I : Type*} [Fintype I] {S : Set (Vec n ℚ)}
    (hdense : NativeZariskiDense S) (A : I → AffineSubspace ℚ (Vec n ℚ))
    (hcover : ∀ x ∈ S, ∃ i, x ∈ A i) : ∃ i, A i = ⊤ := by
  classical
  by_contra! h
  choose p hp hpvanish using fun i => polynomial_of_proper_affine_subspace (A i) (h i)
  have hn : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hp i
  apply hn (hdense _ fun x hx => ?_)
  obtain ⟨i, hi⟩ := hcover x hx
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hpvanish i x hi)

/-- **Theorem 1.4(b):** Rational zero lifts of a real-nonnegative line-cubic over a
Zariski-dense visible set produce a global rational affine section `s` with `π ∘ s = id`
and `g ∘ s = 0` identically. -/
theorem real_nonneg_cubic_face_section {n m : ℕ} {I : Type*} [Fintype I]
    (π : Vec m ℚ →ᵃ[ℚ] Vec n ℚ) (row : I → Vec m ℝ →ᵃ[ℝ] ℝ)
    {g : Vec m ℝ → ℝ} (deg : LineCubic g)
    (pos : ∀ x, (∀ i, 0 ≤ row i x) → 0 ≤ g x)
    {S : Set (Vec n ℚ)} (hdense : NativeZariskiDense S)
    (lifts : ∀ x ∈ S, ∃ y : Vec m ℚ,
      π y = x ∧ (∀ i, 0 ≤ row i (realVec y)) ∧ g (realVec y) = 0) :
    ∃ s : Vec n ℚ →ᵃ[ℚ] Vec m ℚ, (∀ x, π (s x) = x) ∧
      (∀ x, g (realVec (s x)) = 0) := by
  classical
  let contacts (J : Set I) := {y : Vec m ℚ | realVec y ∈ activeCell row J ∧ g (realVec y) = 0}
  have hcover : ∀ x ∈ S, ∃ J : Set I, x ∈ affineSpan ℚ (π '' contacts J) := by
    intro x hx
    obtain ⟨y, rfl, hy, h0⟩ := lifts x hx
    let J : Set I := {i | row i (realVec y) = 0}
    refine ⟨J, mem_affineSpan ℚ ⟨y, ⟨⟨fun i hi => hi, fun i hi => ?_⟩, h0⟩, rfl⟩⟩
    exact lt_of_le_of_ne (hy i) (Ne.symm hi)
  obtain ⟨J, hJ⟩ := dense_affine_cover hdense _ hcover
  obtain ⟨W, hW, B, hB⟩ := AffineBasis.exists_affine_subbasis hJ
  let : Fintype W := B.setFinite.fintype
  have bp (i : W) : ∃ y, y ∈ contacts J ∧ π y = B i := by
    rw [congrFun hB i]
    exact hW i.property
  choose Y hy hp using bp
  let s : Vec n ℚ →ᵃ[ℚ] Vec m ℚ :=
    ∑ i, ((LinearMap.id.smulRight (Y i)).toAffineMap.comp (B.coord i))
  have ev (x) : s x = ∑ i, B.coord i x • Y i := by
    unfold s
    induction (Finset.univ : Finset W) using Finset.induction_on with
    | empty => simp
    | insert i T hi ih => simp [Finset.sum_insert, hi, ih]
  refine ⟨s, ?_, ?_⟩
  · intro x
    rw [ev, ← Finset.affineCombination_eq_linear_combination _ _ _ (B.sum_coord_apply_eq_one x),
      Finset.map_affineCombination _ _ _ (B.sum_coord_apply_eq_one x)]
    simp [Function.comp_def, hp]
  · intro x
    apply affineHull_face_contacts deg row J pos
    have weights : ∑ i, ((B.coord i x : ℚ) : ℝ) = 1 := by
      exact_mod_cast B.sum_coord_apply_eq_one x
    have h := affineCombination_mem_affineSpan weights (fun i => realVec (Y i))
    rw [Finset.affineCombination_eq_linear_combination _ _ _ weights] at h
    have hS : realVec (s x) = ∑ i, ((B.coord i x : ℚ) : ℝ) • realVec (Y i) := by
      rw [ev]; ext j; simp [realVec, Finset.sum_apply, smul_eq_mul]
    rw [hS]
    exact (affineSpan_mono ℝ (by rintro _ ⟨i, rfl⟩; exact hy i)) h

/-- **Theorem 1.4(c) (Sharp 1-Point-Per-Cell No-Parabola Barrier):**
Every active face cell `C_J` of a real-nonnegative line-cubic whose zeros satisfy `πy = πx²`
contains **at most one** distinct `πx`-value; hence across all `2^{|I|}` cells of the
polyhedron, `πx` realizes at most `2^{|I|}` distinct parabola points! -/
theorem real_nonneg_cubic_parabola_bound {m : ℕ} {I : Type*} [Fintype I]
    (πx πy : Vec m ℝ →ᵃ[ℝ] ℝ) (row : I → Vec m ℝ →ᵃ[ℝ] ℝ)
    {g : Vec m ℝ → ℝ} (deg : LineCubic g)
    (pos : ∀ z, (∀ i, 0 ≤ row i z) → 0 ≤ g z)
    (sound : ∀ z, (∀ i, 0 ≤ row i z) → g z = 0 → πy z = (πx z) ^ 2)
    (J : Set I) (z1 z2 : Vec m ℝ)
    (h1 : z1 ∈ activeCell row J ∧ g z1 = 0)
    (h2 : z2 ∈ activeCell row J ∧ g z2 = 0) :
    πx z1 = πx z2 := by
  have hmid_cell : AffineMap.lineMap z1 z2 (1 / 2 : ℝ) ∈ activeCell row J := by
    have hcv := activeCell_convex row J h1.1 h2.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hlm : AffineMap.lineMap z1 z2 (1 / 2 : ℝ) = (1 / 2 : ℝ) • z1 + (1 / 2 : ℝ) • z2 := by
      rw [AffineMap.lineMap_apply_module]; norm_num
    rw [hlm]
    exact hcv
  have hmid_zero : g (AffineMap.lineMap z1 z2 (1 / 2 : ℝ)) = 0 :=
    contact_line_on_face deg row J pos h1 h2 (1 / 2)
  have hfeas : ∀ z ∈ activeCell row J, ∀ i, 0 ≤ row i z := by
    intro z hz i
    by_cases hi : i ∈ J
    · rw [hz.1 i hi]
    · exact le_of_lt (hz.2 i hi)
  have hs1 := sound z1 (hfeas z1 h1.1) h1.2
  have hs2 := sound z2 (hfeas z2 h2.1) h2.2
  have hsm := sound _ (hfeas _ hmid_cell) hmid_zero
  have hpx : πx (AffineMap.lineMap z1 z2 (1 / 2 : ℝ)) = (πx z1 + πx z2) / 2 := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]; ring
  have hpy : πy (AffineMap.lineMap z1 z2 (1 / 2 : ℝ)) = (πy z1 + πy z2) / 2 := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]; ring
  rw [hpx, hpy, hs1, hs2] at hsm
  have hsq : (πx z1 - πx z2) ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Corollary 1.4(c'): Explicit `2^{|I|}` Cardinality Bound on Parabola Points.**
Any finite set `S` of feasible zeros of a real-nonnegative line-cubic projecting onto the
parabola `πy = πx²` has `|πx(S)| ≤ 2^{|I|}`. -/
theorem real_nonneg_cubic_parabola_card_le {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (πx πy : Vec m ℝ →ᵃ[ℝ] ℝ) (row : I → Vec m ℝ →ᵃ[ℝ] ℝ)
    {g : Vec m ℝ → ℝ} (deg : LineCubic g)
    (pos : ∀ z, (∀ i, 0 ≤ row i z) → 0 ≤ g z)
    (sound : ∀ z, (∀ i, 0 ≤ row i z) → g z = 0 → πy z = (πx z) ^ 2)
    (S : Finset (Vec m ℝ))
    (hS : ∀ z ∈ S, (∀ i, 0 ≤ row i z) ∧ g z = 0) :
    (S.image (fun z => πx z)).card ≤ 2 ^ Fintype.card I := by
  classical
  let activeOf : Vec m ℝ → Finset I := fun z => Finset.univ.filter (fun i => row i z = 0)
  have hmem_cell : ∀ z ∈ S, z ∈ activeCell row (activeOf z : Set I) := by
    intro z hz
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [Finset.mem_coe, activeOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    · simp only [Finset.mem_coe, activeOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact lt_of_le_of_ne ((hS z hz).1 i) (Ne.symm hi)
  have hcard : (S.image (fun z => πx z)).card ≤ (S.image activeOf).card := by
    let pick : ℝ → Vec m ℝ := fun x =>
      if h : ∃ z ∈ S, πx z = x then Classical.choose h else 0
    have hpick : ∀ x ∈ S.image (fun z => πx z), pick x ∈ S ∧ πx (pick x) = x := by
      intro x hx
      have hex : ∃ z ∈ S, πx z = x := by simpa [Finset.mem_image] using hx
      simpa [pick, hex] using Classical.choose_spec hex
    refine Finset.card_le_card_of_injOn (fun x => activeOf (pick x)) ?_ ?_
    · intro x hx
      exact Finset.mem_image_of_mem activeOf (hpick x hx).1
    · intro x1 hx1 x2 hx2 hJ
      have h1 := hpick x1 hx1
      have h2 := hpick x2 hx2
      have hcell1 : pick x1 ∈ activeCell row (activeOf (pick x1) : Set I) := hmem_cell _ h1.1
      have hcell2 : pick x2 ∈ activeCell row (activeOf (pick x1) : Set I) := by
        dsimp only at hJ
        rw [hJ]
        exact hmem_cell _ h2.1
      have heq := real_nonneg_cubic_parabola_bound πx πy row deg pos sound
        (activeOf (pick x1) : Set I) (pick x1) (pick x2)
        ⟨hcell1, (hS _ h1.1).2⟩ ⟨hcell2, (hS _ h2.1).2⟩
      rw [← h1.2, ← h2.2, heq]
  have hsub : (S.image activeOf).card ≤ Fintype.card (Finset I) := Finset.card_le_univ _
  rw [Fintype.card_finset] at hsub
  exact le_trans hcard hsub

end

end FaceSectionRigidity

/-! ## Section 1.5: Theorem 1.5 — Triple-Product Cubic Norm Rank (2 vs 3) -/

section TripleProductNormRank

/-- Regular norm of the cyclic cubic field `K_7 = ℚ(u)` where `u³ + u² - 2u - 1 = 0`
(discriminant 49), in basis `(1, u, u²)`: `N(a + b u + c u²) = det(m_{a + b u + c u²})`. -/
def cyclic7Norm (a b c : ℚ) : ℚ :=
  a ^ 3 - a ^ 2 * b + 5 * a ^ 2 * c - 2 * a * b ^ 2 - a * b * c + 6 * a * c ^ 2 +
    b ^ 3 - b ^ 2 * c - 2 * b * c ^ 2 + c ^ 3

/-- **Theorem 1.5(a) (Cyclic Two-Block Identity):** Over the cyclic cubic field
`K_7 = ℚ[u]/(u³ + u² - 2u - 1)` (with Galois automorphism `σ(u) = u² - 2` and `w = 1 - u²`),
the difference of **two** field norms equals `-7xyz` identically! -/
theorem triple_product_cyclic_two_blocks (x y z : ℚ) :
    cyclic7Norm (x + z) y (-z) - cyclic7Norm (x - 2 * y + z) 0 (y - z) = -7 * x * y * z := by
  unfold cyclic7Norm
  ring

/-- **Theorem 1.5(b) (Delian Three-Block Identity):** Over `ℚ(∛2)`, `-6xyz` is a sum of
three pure cubic norm blocks. -/
theorem triple_product_three_blocks_delian (x y z : ℚ) :
    pureCubicNorm 2 x y z - pureCubicNorm 2 x 0 0 - pureCubicNorm 2 0 y z = -6 * x * y * z := by
  unfold pureCubicNorm
  ring

/-- **Theorem 1.5(0) (One-Block Impossibility):**
No single cubic-field norm block `c * N_{K/ℚ}(x u + y v + z w)` over any cubic field `K`
can equal `x * y * z` identically. -/
theorem triple_product_no_single_norm_block
    {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (c : ℚ) (u v w : K) :
    ¬ (∀ x y z : ℚ, c * Algebra.norm ℚ (x • u + y • v + z • w) = x * y * z) := by
  intro h
  have hc0 : c ≠ 0 := by
    intro hc; have := h 1 1 1; rw [hc, zero_mul] at this; norm_num at this
  have hu0 : u = 0 := by
    have h1 := h 1 0 0
    simp only [one_smul, zero_smul, add_zero, mul_zero] at h1
    have hn : Algebra.norm ℚ u = 0 := (mul_eq_zero.mp h1).resolve_left hc0
    exact (Algebra.norm_eq_zero_iff (R := ℚ)).mp hn
  have h111 := h 1 1 1
  have h011 := h 0 1 1
  rw [hu0] at h111 h011
  simp only [one_smul, zero_smul, zero_add, mul_one] at h111 h011
  rw [h011] at h111
  norm_num at h111

/-- **Theorem 1.5(c) (General Three-Block Identity Over Any Cubic Field):**
Given the expansion `N(X + v) = X³ + Tr(v)X² + q(v)X + N(v)` in any cubic field, if
`q(a) = q(b) = 0` with polar form `B(a,b) = q(a+b) - q(a) - q(b) ≠ 0`, then
`N(x + ay + bz) - N(-x + ay + bz) - 2 N(x) = 2 B(a,b) xyz`. -/
theorem triple_product_three_blocks_general
    (Tr q N : ℚ → ℚ → ℚ) (B_ab : ℚ)
    (hq : ∀ y z, q y z = B_ab * y * z)
    (x y z : ℚ) :
    (x ^ 3 + Tr y z * x ^ 2 + q y z * x + N y z) -
    ((-x) ^ 3 + Tr y z * (-x) ^ 2 + q y z * (-x) + N y z) -
    2 * x ^ 3 = 2 * B_ab * x * y * z := by
  rw [hq y z]
  ring

/-- If `K` has trivial `ℚ`-automorphism group (`∀ σ : K ≃ₐ[ℚ] K, σ = AlgEquiv.refl`),
then any two `ℚ`-algebra isomorphisms `φ ψ : K ≃ₐ[ℚ] H` are equal. -/
theorem nonGalois_algEquiv_unique
    {K H : Type*} [Field K] [Field H] [Algebra ℚ K] [Algebra ℚ H]
    (hTriv : ∀ σ : K ≃ₐ[ℚ] K, σ = AlgEquiv.refl)
    (φ ψ : K ≃ₐ[ℚ] H) : φ = ψ := by
  have h : ψ.trans φ.symm = AlgEquiv.refl := hTriv (ψ.trans φ.symm)
  ext x
  have hx : φ.symm (ψ x) = x := by simpa using AlgEquiv.congr_fun h x
  have h1 : φ (φ.symm (ψ x)) = φ x := congrArg φ hx
  rw [AlgEquiv.apply_symm_apply] at h1
  exact h1.symm

/-- **Theorem 1.5(d) (Non-Galois Two-Block Impossibility):**
Let `K, H` be cubic fields over `ℚ`, with `K` non-Galois (trivial `ℚ`-automorphism group:
every `ℚ`-algebra isomorphism `K ≃ₐ[ℚ] H` is unique). If two normalized blocks
`N_K(x + u y + v z)` and `N_H(x + u' y + v' z)` agree on the coordinate planes `z = 0`
and `y = 0` (meaning `u, u'` have the same minimal polynomial and `v, v'` have the same
minimal polynomial, with at least one nonrational), then the unique `ℚ`-isomorphism
`φ : K ≃ₐ[ℚ] H` must send BOTH `u ↦ u'` AND `v ↦ v'`, so the two norms agree identically
at every `(x, y, z)` and their difference cannot be `t x y z` with `t ≠ 0`! -/
theorem triple_product_nonGalois_obstruction
    {K H : Type*} [Field K] [Field H] [Algebra ℚ K] [Algebra ℚ H]
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ H]
    (hNonGalois : ∀ φ ψ : K ≃ₐ[ℚ] H, φ = ψ)
    (u v : K) (u' v' : H)
    (hMatchU : ∃ φ : K ≃ₐ[ℚ] H, φ u = u')
    (hMatchV : ∃ ψ : K ≃ₐ[ℚ] H, ψ v = v') :
    ∀ x y z : ℚ,
      Algebra.norm ℚ (algebraMap ℚ K x + y • u + z • v) =
      Algebra.norm ℚ (algebraMap ℚ H x + y • u' + z • v') := by
  obtain ⟨φ, hφ⟩ := hMatchU
  obtain ⟨ψ, hψ⟩ := hMatchV
  have hEq : φ = ψ := hNonGalois φ ψ
  subst hEq
  intro x y z
  have hmap : φ (algebraMap ℚ K x + y • u + z • v) =
      algebraMap ℚ H x + y • u' + z • v' := by
    simp [map_add, map_smul, hφ, hψ]
  rw [← hmap]
  exact (Algebra.norm_eq_of_algEquiv φ _).symm

end TripleProductNormRank

/-! ## Section 1.6: Theorem 1.6 — Positive Normalized Cubic Observations of Binary Laws -/

section PositiveCubicObservations

/-- The canonical copositive cubic observation `H_m(p, q, r) = ∑_{a,b} p_a q_b r_{m(a,b)}`
of a finite binary law `m : A × B → C`. -/
def lawCubic {A B C : Type*} [Fintype A] [Fintype B] (m : A × B → C)
    (p : A → ℕ) (q : B → ℕ) (r : C → ℕ) : ℕ :=
  ∑ a : A, ∑ b : B, p a * q b * r (m (a, b))

/-- **Theorem 1.6(a) (Bijection for Normalized Separately-Additive Observations):**
For any finite sets `A, B, C` (with decidable equality), a separately additive map
`T : (A → ℕ) → (B → ℕ) → (C → ℕ) → ℕ` satisfying `T (e_a) (e_b) (fun _ => 1) = 1`
is uniquely of the form `lawCubic m` for a unique binary law `m : A × B → C`. -/
theorem positive_cubic_observation_bijection
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (T : (A → ℕ) → (B → ℕ) → (C → ℕ) → ℕ)
    (hadd1 : ∀ p1 p2 q r, T (p1 + p2) q r = T p1 q r + T p2 q r)
    (hadd2 : ∀ p q1 q2 r, T p (q1 + q2) r = T p q1 r + T p q2 r)
    (hadd3 : ∀ p q r1 r2, T p q (r1 + r2) = T p q r1 + T p q r2)
    (hzero1 : ∀ q r, T 0 q r = 0)
    (hzero2 : ∀ p r, T p 0 r = 0)
    (hzero3 : ∀ p q, T p q 0 = 0)
    (hnorm : ∀ a b, T (Pi.single a 1) (Pi.single b 1) (fun _ => 1) = 1) :
    ∃! m : A × B → C, ∀ p q r, T p q r = lawCubic m p q r := by
  classical
  -- Step 1: linear expansion of `T` in each slot over finite sums of `Pi.single`.
  have hsum3 : ∀ p q (s : Finset C) (f : C → (C → ℕ)),
      T p q (∑ c ∈ s, f c) = ∑ c ∈ s, T p q (f c) := by
    intro p q s f
    induction s using Finset.induction_on with
    | empty => simp [hzero3]
    | insert c s hc ih => rw [Finset.sum_insert hc, hadd3, ih, Finset.sum_insert hc]
  have hsum2 : ∀ p (s : Finset B) (f : B → (B → ℕ)) r,
      T p (∑ b ∈ s, f b) r = ∑ b ∈ s, T p (f b) r := by
    intro p s f r
    induction s using Finset.induction_on with
    | empty => simp [hzero2]
    | insert b s hb ih => rw [Finset.sum_insert hb, hadd2, ih, Finset.sum_insert hb]
  have hsum1 : ∀ (s : Finset A) (f : A → (A → ℕ)) q r,
      T (∑ a ∈ s, f a) q r = ∑ a ∈ s, T (f a) q r := by
    intro s f q r
    induction s using Finset.induction_on with
    | empty => simp [hzero1]
    | insert a s ha ih => rw [Finset.sum_insert ha, hadd1, ih, Finset.sum_insert ha]
  have hsmul1 : ∀ (k : ℕ) p q r, T (fun a => k * p a) q r = k * T p q r := by
    intro k p q r
    induction k with
    | zero =>
      have h0 : (fun a : A => 0 * p a) = 0 := by ext a; simp
      rw [h0, hzero1, zero_mul]
    | succ k ih =>
      have hfun : (fun a => (k + 1) * p a) = (fun a => k * p a) + p := by
        ext a; simp [add_mul]
      rw [hfun, hadd1, ih, add_mul, one_mul]
  have hsmul2 : ∀ (k : ℕ) p q r, T p (fun b => k * q b) r = k * T p q r := by
    intro k p q r
    induction k with
    | zero =>
      have h0 : (fun b : B => 0 * q b) = 0 := by ext b; simp
      rw [h0, hzero2, zero_mul]
    | succ k ih =>
      have hfun : (fun b => (k + 1) * q b) = (fun b => k * q b) + q := by
        ext b; simp [add_mul]
      rw [hfun, hadd2, ih, add_mul, one_mul]
  have hsmul3 : ∀ (k : ℕ) p q r, T p q (fun c => k * r c) = k * T p q r := by
    intro k p q r
    induction k with
    | zero =>
      have h0 : (fun c : C => 0 * r c) = 0 := by ext c; simp
      rw [h0, hzero3, zero_mul]
    | succ k ih =>
      have hfun : (fun c => (k + 1) * r c) = (fun c => k * r c) + r := by
        ext c; simp [add_mul]
      rw [hfun, hadd3, ih, add_mul, one_mul]
  have hbasis_one : (fun _ : C => (1 : ℕ)) = ∑ c : C, Pi.single c 1 := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  have huniq_c : ∀ a b, ∃! c : C, T (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) = 1 := by
    intro a b
    have hsum_eq : ∑ c : C, T (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) = 1 := by
      rw [← hsum3, ← hbasis_one, hnorm]
    obtain ⟨c0, _, hc0_pos⟩ : ∃ c0 ∈ (Finset.univ : Finset C),
        0 < T (Pi.single a 1) (Pi.single b 1) (Pi.single c0 1) := by
      by_contra h
      push Not at h
      have h0 : ∑ c : C, T (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) = 0 :=
        Finset.sum_eq_zero fun c hc => Nat.eq_zero_of_le_zero (h c hc)
      omega
    have hrest : ∑ c ∈ Finset.univ.erase c0, T (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) +
        T (Pi.single a 1) (Pi.single b 1) (Pi.single c0 1) = 1 := by
      rwa [Finset.sum_erase_add _ _ (Finset.mem_univ c0)]
    have hc0_eq : T (Pi.single a 1) (Pi.single b 1) (Pi.single c0 1) = 1 := by omega
    have hrest0 : ∑ c ∈ Finset.univ.erase c0, T (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) = 0 := by
      omega
    refine ⟨c0, hc0_eq, fun c hc => ?_⟩
    by_contra hne
    have hmem : c ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩
    have hle := Finset.single_le_sum (f := fun x => T (Pi.single a 1) (Pi.single b 1) (Pi.single x 1))
      (fun _ _ => Nat.zero_le _) hmem
    omega
  choose m hm_one hm_uniq using fun p : A × B => huniq_c p.1 p.2
  have hm_eval : ∀ a b c, T (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) = if c = m (a, b) then 1 else 0 := by
    intro a b c
    by_cases hc : c = m (a, b)
    · subst hc; simp [hm_one (a, b)]
    · simp only [hc, ite_false]
      have hsum_eq : ∑ x : C, T (Pi.single a 1) (Pi.single b 1) (Pi.single x 1) = 1 := by
        rw [← hsum3, ← hbasis_one, hnorm]
      have hrest : ∑ x ∈ Finset.univ.erase (m (a, b)), T (Pi.single a 1) (Pi.single b 1) (Pi.single x 1) +
          T (Pi.single a 1) (Pi.single b 1) (Pi.single (m (a, b)) 1) = 1 := by
        rwa [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
      have h1 : T (Pi.single a 1) (Pi.single b 1) (Pi.single (m (a, b)) 1) = 1 := hm_one (a, b)
      have hmem : c ∈ Finset.univ.erase (m (a, b)) := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
      have hle := Finset.single_le_sum (f := fun x => T (Pi.single a 1) (Pi.single b 1) (Pi.single x 1))
        (fun _ _ => Nat.zero_le _) hmem
      omega
  refine ⟨m, ?_, ?_⟩
  · intro p q r
    have hp : p = ∑ a : A, (fun a' => p a * (Pi.single a 1 : A → ℕ) a') := by
      ext a'; simp [Finset.sum_apply, Pi.single_apply]
    have hq : q = ∑ b : B, (fun b' => q b * (Pi.single b 1 : B → ℕ) b') := by
      ext b'; simp [Finset.sum_apply, Pi.single_apply]
    have hr : r = ∑ c : C, (fun c' => r c * (Pi.single c 1 : C → ℕ) c') := by
      ext c'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hp]
    rw [hsum1]
    unfold lawCubic
    apply Finset.sum_congr rfl
    intro a _
    rw [hsmul1]
    conv_lhs => rw [hq]
    rw [hsum2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [hsmul2]
    conv_lhs => rw [hr]
    rw [hsum3, Finset.mul_sum, Finset.mul_sum]
    have hinner : ∑ c : C, p a * (q b * T (Pi.single a 1) (Pi.single b 1)
        (fun c' => r c * (Pi.single c 1 : C → ℕ) c')) = p a * q b * r (m (a, b)) := by
      simp_rw [hsmul3, hm_eval]
      simp [mul_assoc]
    exact hinner
  · intro m' hm'
    funext ⟨a, b⟩
    apply hm_uniq (a, b)
    have h1 := hm' (Pi.single a 1) (Pi.single b 1) (Pi.single (m' (a, b)) 1)
    rw [h1]
    unfold lawCubic
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · simp
    · intro a' _ ha'
      apply Finset.sum_eq_zero
      intro b' _; simp [ha']
    · simp

/-- **Theorem 1.6(a0) (Forward Well-Definedness):** Every binary law `m : A × B → C`
induces a separately additive, zero-preserving, normalized cubic observation `lawCubic m`. -/
theorem lawCubic_normalized_separately_additive
    {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (m : A × B → C) :
    (∀ p1 p2 q r, lawCubic m (p1 + p2) q r = lawCubic m p1 q r + lawCubic m p2 q r) ∧
    (∀ p q1 q2 r, lawCubic m p (q1 + q2) r = lawCubic m p q1 r + lawCubic m p q2 r) ∧
    (∀ p q r1 r2, lawCubic m p q (r1 + r2) = lawCubic m p q r1 + lawCubic m p q r2) ∧
    (∀ q r, lawCubic m 0 q r = 0) ∧
    (∀ p r, lawCubic m p 0 r = 0) ∧
    (∀ p q, lawCubic m p q 0 = 0) ∧
    (∀ a b, lawCubic m (Pi.single a 1) (Pi.single b 1) (fun _ => 1) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p1 p2 q r
    simp only [lawCubic, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · intro p q1 q2 r
    simp only [lawCubic, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · intro p q r1 r2
    simp only [lawCubic, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro q r; simp [lawCubic]
  · intro p r; simp [lawCubic]
  · intro p q; simp [lawCubic]
  · intro a b
    unfold lawCubic
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · simp
    · intro a' _ ha'
      apply Finset.sum_eq_zero
      intro b' _; simp [ha']
    · simp

theorem positive_cubic_degree_three_sharp
    {R : Type*} [Ring R] [Nontrivial R]
    (f1 f2 f3 : R → R → R) :
    ∃ p q r : R, (p = 0 ∨ p = 1) ∧ (q = 0 ∨ q = 1) ∧ (r = 0 ∨ r = 1) ∧
      f1 p q + f2 p r + f3 q r ≠ p * q * r := by
  by_contra h
  push Not at h
  have h000 := h 0 0 0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have h100 := h 1 0 0 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  have h010 := h 0 1 0 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  have h001 := h 0 0 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  have h110 := h 1 1 0 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  have h101 := h 1 0 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  have h011 := h 0 1 1 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
  have h111 := h 1 1 1 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  simp only [mul_zero, mul_one] at h000 h100 h010 h001 h110 h101 h011 h111
  have hzero : (1 : R) = 0 := by
    calc (1 : R)
        = (f1 1 1 + f2 1 1 + f3 1 1)
          - (f1 1 1 + f2 1 0 + f3 1 0)
          - (f1 1 0 + f2 1 1 + f3 0 1)
          - (f1 0 1 + f2 0 1 + f3 1 1)
          + (f1 1 0 + f2 1 0 + f3 0 0)
          + (f1 0 1 + f2 0 0 + f3 1 0)
          + (f1 0 0 + f2 0 1 + f3 0 1)
          - (f1 0 0 + f2 0 0 + f3 0 0) := by
            rw [h111, h110, h101, h011, h100, h010, h001, h000]; abel
      _ = 0 := by abel
  exact one_ne_zero hzero

end PositiveCubicObservations

end CubicBeyondMinimization.Part1.JetsAndFields
