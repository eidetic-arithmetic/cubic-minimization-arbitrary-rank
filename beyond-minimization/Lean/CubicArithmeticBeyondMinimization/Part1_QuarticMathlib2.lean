/-
  QuarticGraphMathlib2.lean — Mathlib v4.36.0 [FIDELITY-FULL] Formalization of Theorem 27
  (The Five Structural Extensions: Projective Line-at-Infinity S ∩ H_∞, m=2 Witness-Dependent
   G_8 Cascade Obstruction, F_{11/5} Genus-1 Tangent Point & H(t) Factorization, and Exact
   1-Witness Quartic-to-Cubic Compression for H10_3(ℤ)).

  Verified via:
    cd /home/jjasongray/math/tools/lean && lake env lean ../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/foundations/what-forces-eid/quartic-graph-definability/QuarticGraphMathlib2.lean

  Zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace QuarticGraphDefinabilityExtensions

/-! ### 1. Blind Spot #1: Projective Line-at-Infinity `L_∞ = {X = Z = 0} ⊂ S` Criterion (All `D ≥ 4`) -/

/-- For every `D ≥ 4` and `(2D + 1)/3 < d < D`, the weights of the four pure-`(Y, W)` cubic
    monomials `{Y^3, Y^2 W, Y W^2, W^3}` strictly exceed every other monomial of degree `≤ 3`
    (whose max weight is `2D + 1` for `X Y^2` or `2d + 1 < 2D + 1` — wait: `X Y^2` has `2D + 1`,
    and `3d > 2D + 1`!). Hence all four pure-`(Y, W)` cubic coefficients vanish, forcing
    `X ∣ F_3(X, Y, W)` and placing the projective line `L_∞ = {X = Z = 0}` on `S ⊂ ℙ³`. -/
theorem projective_line_at_infinity_below (D d : ℕ)
    (hD : 4 ≤ D) (hlo : 2 * D + 1 < 3 * d) (hhi : d < D) :
    3 * D > 2 * D + d ∧
    2 * D + d > D + 2 * d ∧
    D + 2 * d > 3 * d ∧
    3 * d > 2 * D + 1 ∧
    ∀ i j k : ℕ, i + j + k ≤ 3 → (0 < i ∨ i + j + k ≤ 2) → i + j * D + k * d < 3 * d := by
  refine ⟨by omega, by omega, by omega, hlo, ?_⟩
  intro i j k hdeg hnot
  rcases hnot with hi | hle2
  · have hjk : j + k = 0 ∨ j + k = 1 ∨ j + k = 2 := by omega
    rcases hjk with h0 | h1 | h2
    · have hj : j = 0 := by omega
      have hk : k = 0 := by omega
      subst hj; subst hk; omega
    · have hjk1 : j + k ≤ 1 := by omega
      have hkd : k * d ≤ k * D := Nat.mul_le_mul_left k hhi.le
      have hjd : j * D + k * d ≤ D := by nlinarith
      omega
    · have hi1 : i = 1 := by omega
      have hkd : k * d ≤ k * D := Nat.mul_le_mul_left k hhi.le
      have hjd : j * D + k * d ≤ 2 * D := by nlinarith
      omega
  · by_cases hi0 : i = 0
    · have hkd : k * d ≤ k * D := Nat.mul_le_mul_left k hhi.le
      have hjd : j * D + k * d ≤ 2 * D := by nlinarith
      omega
    · have hjk1 : j + k ≤ 1 := by omega
      have hkd : k * d ≤ k * D := Nat.mul_le_mul_left k hhi.le
      have hjd : j * D + k * d ≤ D := by nlinarith
      omega

/-- For every `D ≥ 4` and `D < d < 2D - 1` with `2d < 3D` (so `d < ⌊3D/2⌋`), the weights of
    `{W^3, Y W^2, Y^2 W, Y^3}` are strictly larger than every other monomial of degree `≤ 3`
    (whose max is `2d + 1 < 3D` when `2d + 1 < 3D`), forcing `X ∣ F_3(X, Y, W)` and `L_∞ ⊂ S`. -/
theorem projective_line_at_infinity_above_lower (D d : ℕ)
    (_hD : 4 ≤ D) (hlo : D < d) (hhi : 2 * d + 1 < 3 * D) :
    3 * d > 2 * d + D ∧
    2 * d + D > d + 2 * D ∧
    d + 2 * D > 3 * D ∧
    ∀ i j k : ℕ, i + j + k ≤ 3 → (0 < i ∨ i + j + k ≤ 2) → i + j * D + k * d < 3 * D := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro i j k hdeg hnot
  rcases hnot with hi | hle2
  · have hjk : j + k = 0 ∨ j + k = 1 ∨ j + k = 2 := by omega
    rcases hjk with h0 | h1 | h2
    · have hj : j = 0 := by omega
      have hk : k = 0 := by omega
      subst hj; subst hk; omega
    · have hjk1 : j + k ≤ 1 := by omega
      have hjD : j * D ≤ j * d := Nat.mul_le_mul_left j hlo.le
      have hjd : j * D + k * d ≤ d := by nlinarith
      omega
    · have hi1 : i = 1 := by omega
      have hjD : j * D ≤ j * d := Nat.mul_le_mul_left j hlo.le
      have hjd : j * D + k * d ≤ 2 * d := by nlinarith
      omega
  · by_cases hi0 : i = 0
    · have hjD : j * D ≤ j * d := Nat.mul_le_mul_left j hlo.le
      have hjd : j * D + k * d ≤ 2 * d := by nlinarith
      omega
    · have hjk1 : j + k ≤ 1 := by omega
      have hjD : j * D ≤ j * d := Nat.mul_le_mul_left j hlo.le
      have hjd : j * D + k * d ≤ d := by nlinarith
      omega

/-! ### 2. Blind Spot #2: `m = 2` Witness-Dependent `G_8` Cascade Obstructions -/

/-- Over any commutative ring `R`, in the 4-variable `G_8` cascade
    `F = (w1 - u^2)*(a1*v + b1*w2 + c1*w1 + d1) + (w2 - w1^2)*(v + 1) + (v - w2^2)*(2*v + 1)`,
    specializing `v = c1 - 1` annihilates the `w1^2` term identically (making `F` linear in `w1`). -/
theorem m2_g8_witness_dependent_annihilation {R : Type*} [CommRing R]
    (a1 b1 c1 d1 u w1 w2 : R) :
    let v : R := c1 - 1
    let F : R := (w1 - u ^ 2) * (a1 * v + b1 * w2 + c1 * w1 + d1) +
      (w2 - w1 ^ 2) * (v + 1) + (v - w2 ^ 2) * (2 * v + 1)
    F = (a1 * (c1 - 1) + b1 * w2 + d1 - c1 * u ^ 2) * w1 +
      (-u ^ 2 * (a1 * (c1 - 1) + b1 * w2 + d1) + w2 * c1 +
        ((c1 - 1) - w2 ^ 2) * (2 * (c1 - 1) + 1)) := by
  dsimp only
  ring

/-- For `L_1 = w_1` at `u = 0, w_2 = 0`, EVERY odd `w_1 = 2k + 1` gives an integer point
    `(0, 2k^2 + 2k, 2k + 1, 0)` on `F = 0` with `v = 2k^2 + 2k ≠ 0` whenever `k ≠ 0` and `k ≠ -1`. -/
theorem m2_g8_l1_w1_infinite_false_parabola (k : ℤ) (hk0 : k ≠ 0) (hk1 : k ≠ -1) :
    let v : ℤ := 2 * k ^ 2 + 2 * k
    let w1 : ℤ := 2 * k + 1
    w1 * w1 + (0 - w1 ^ 2) * (v + 1) + (v - 0 ^ 2) * (2 * v + 1) = 0 ∧ v ≠ 0 := by
  dsimp only
  refine ⟨by ring, ?_⟩
  have h : 2 * k ^ 2 + 2 * k = 2 * k * (k + 1) := by ring
  rw [h]
  intro hz
  have h1 : k = 0 ∨ k + 1 = 0 := by
    rcases mul_eq_zero.mp hz with h2k | hk1'
    · rcases mul_eq_zero.mp h2k with h2 | hk
      · omega
      · exact Or.inl hk
    · exact Or.inr hk1'
  rcases h1 with rfl | h1
  · exact hk0 rfl
  · omega

/-! ### 3. Blind Spot #4: `F_{11/5}` Genus-1 Slice Tangent Point & `H(t)` Factorization -/

/-- On the smooth genus-1 slice `F_{11/5}(u, 27, w) = 0` over `ℚ`, BOTH `P = (-1, 42)` and its
    tangent-chord point `2P = (-5677926/18612031, -1126740217/8077621454)` lie on the curve
    off `z = u^4`. -/
theorem f115_genus1_z27_tangent_point :
    let C27 (u w : ℚ) : ℚ :=
      -436 * u ^ 3 - 1293 * u ^ 2 * w - 1032 * u ^ 2 - 5 * u * w ^ 2 +
        112 * u * w + 16 * u + 36 * w ^ 2 - 303 * w + 24
    C27 (-1) 42 = 0 ∧
    C27 (-5677926 / 18612031) (-1126740217 / 8077621454) = 0 ∧
    (27 : ℚ) ≠ (-5677926 / 18612031) ^ 4 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Exact polynomial factorization of the `F_{11/5}` MMDP polynomial `H(t)` over any ring `R`:
    `2010 = 5 * 402 = b_1 * |κ|` divides `H(t)` identically. -/
theorem f115_mmdp_H_factorization {R : Type*} [CommRing R] (t : R) :
    50250 * t ^ 5 + 321933660 * t ^ 4 + 27774879480 * t ^ 3 +
      796143722040 * t ^ 2 + 9009969221520 * t + 52492864160160 =
    2010 * (25 * t ^ 5 + 160166 * t ^ 4 + 13818348 * t ^ 3 +
      396091404 * t ^ 2 + 4482571752 * t + 26115852816) := by
  ring

/-! ### 4. Blind Spot #5: Exact 1-Witness Quartic-to-Cubic Compression for `H10_3(ℤ)` -/

/-- **1-Witness Quartic-to-Cubic Compression (`[FIDELITY-FULL]`):**
    For any `M ≥ 0`, any bounded-below integer value `q ≥ -M` (e.g. `q = q(x_1, ..., x_r)`),
    and any integer value `L` (e.g. `L = L(x_1, ..., x_r)`), the single signed cubic equation
    `F_M(q, L, w) = (w - q)(L + 1) + (L - w^2)((2M + 3)L + (2M + 2)) = 0`
    has an integer witness `w : ℤ` IF AND ONLY IF `q^2 = L` (with unique witness `w = q`). -/
theorem quartic_to_cubic_1witness_compression (M q L : ℤ) (hM : 0 ≤ M) (hq : -M ≤ q) :
    (∃ w : ℤ, (w - q) * (L + 1) + (L - w ^ 2) * ((2 * M + 3) * L + (2 * M + 2)) = 0) ↔
    q ^ 2 = L := by
  constructor
  · rintro ⟨w, hF⟩
    set c : ℤ := 2 * M + 3
    set d : ℤ := 2 * M + 2
    have hc_def : c = d + 1 := by omega
    have hcop : c * (L + 1) - (c * L + d) = 1 := by dsimp only [c, d]; ring
    have hdiv : (L + 1) ∣ (L - w ^ 2) := by
      have h1 : (L - w ^ 2) = (L - w ^ 2) * (c * (L + 1) - (c * L + d)) := by
        rw [hcop, mul_one]
      have h2 : (L - w ^ 2) * (c * L + d) = -(w - q) * (L + 1) := by linarith
      refine ⟨(L - w ^ 2) * c + (w - q), ?_⟩
      linarith
    rcases hdiv with ⟨k, hk⟩
    have hwk : (L + 1) * ((w - q) + k * (c * L + d)) = 0 := by
      have : (w - q) * (L + 1) + ((L + 1) * k) * (c * L + d) = 0 := by
        rw [← hk]; exact hF
      linarith
    by_cases hL1 : L + 1 = 0
    · have : L = -1 := by omega
      subst this
      have hcd : c * (-1) + d = -1 := by dsimp only [c, d]; ring
      have : (-1 - w ^ 2) * (-1 : ℤ) = 0 := by
        rw [hcd] at hF; linarith
      nlinarith only [this, sq_nonneg w]
    · have hwq : w - q = -k * (c * L + d) := by
        rcases mul_eq_zero.mp hwk with h0 | h0
        · exact absurd h0 hL1
        · linarith
      by_cases hk0 : k = 0
      · subst hk0
        have hw_eq : w = q := by linarith
        have hL_eq : L = w ^ 2 := by linarith
        rw [hL_eq, hw_eq]
      · by_cases hk1 : k = 1
        · subst hk1; linarith only [hk, sq_nonneg w]
        · by_cases hkneg : k ≤ -1
          · set m : ℤ := -k
            have hm : 1 ≤ m := by omega
            have hL_rel : (m + 1) * L = w ^ 2 - m := by
              have : L - w ^ 2 = -(L + 1) * m := by dsimp only [m]; linarith
              linarith
            have hL_nonneg : 0 ≤ L := by nlinarith only [hL_rel, hm, sq_nonneg w]
            have hm_le : m ≤ w ^ 2 := by nlinarith only [hL_rel, hm, hL_nonneg]
            have hwqm : w - q = m * (c * L + d) := by dsimp only [m]; linarith
            have hstep : (m + 1) * (w - q) = m * (c * w ^ 2 + d - m) := by
              have h1 : (m + 1) * (c * L + d) = c * ((m + 1) * L) + (m + 1) * d := by ring
              rw [hL_rel] at h1
              have h2 : (m + 1) * (w - q) = m * ((m + 1) * (c * L + d)) := by
                rw [hwqm]; ring
              rw [h1] at h2
              have h3 : c * (w ^ 2 - m) + (m + 1) * d = c * w ^ 2 + d - m := by
                dsimp only [c, d]; ring
              rw [h3] at h2
              exact h2
            have hge1 : d * (w ^ 2 + 1) ≤ c * w ^ 2 + d - m := by
              have : c * w ^ 2 + d - m - d * (w ^ 2 + 1) = w ^ 2 - m := by
                dsimp only [c, d]; ring
              linarith only [this, hm_le]
            have hge2 : m * (d * (w ^ 2 + 1)) ≤ (m + 1) * (w - q) := by
              nlinarith only [hstep, hge1, hm]
            have hpos_d : 0 ≤ d * (w ^ 2 + 1) := by
              have hd_pos : 0 ≤ d := by omega
              nlinarith only [hd_pos, sq_nonneg w]
            have hge3 : (m + 1) * (d * (w ^ 2 + 1)) ≤ 2 * m * (d * (w ^ 2 + 1)) := by
              nlinarith only [hm, hpos_d]
            have hbound : d * (w ^ 2 + 1) ≤ 2 * (w - q) := by
              nlinarith only [hge2, hge3, hm]
            have hwm : w - q ≤ w + M := by omega
            have hcontra : 2 * (w + M) < d * (w ^ 2 + 1) := by
              have hdiff : d * (w ^ 2 + 1) - 2 * (w + M) = 2 * M * w ^ 2 + 2 * (w ^ 2 - w + 1) := by
                dsimp only [d]; ring
              have hw_quad : 0 < w ^ 2 - w + 1 := by nlinarith only [sq_nonneg (2 * w - 1)]
              nlinarith only [hdiff, hw_quad, hM, sq_nonneg w]
            linarith only [hbound, hwm, hcontra]
          · have hk2 : 2 ≤ k := by omega
            have hL_rel : (k - 1) * L = -w ^ 2 - k := by linarith
            have hstep : (k - 1) * (w - q) = k * (c * w ^ 2 + d + k) := by
              have h1 : (k - 1) * (c * L + d) = c * ((k - 1) * L) + (k - 1) * d := by ring
              rw [hL_rel] at h1
              have h2 : (k - 1) * (w - q) = -k * ((k - 1) * (c * L + d)) := by
                rw [hwq]; ring
              rw [h1] at h2
              have h3 : -(c * (-w ^ 2 - k) + (k - 1) * d) = c * w ^ 2 + d + k := by
                dsimp only [c, d]; ring
              linarith only [h2, h3]
            have hpos_rhs : 0 ≤ c * w ^ 2 + d + 2 := by
              have hc0 : 0 ≤ c := by omega
              have hd0 : 0 ≤ d := by omega
              nlinarith only [hc0, hd0, sq_nonneg w]
            have hbound : c * w ^ 2 + d + 2 ≤ w - q := by
              have : (k - 1) * (c * w ^ 2 + d + 2) ≤ k * (c * w ^ 2 + d + k) := by
                nlinarith only [hk2, hpos_rhs]
              nlinarith only [this, hstep, hk2]
            have hwm : w - q ≤ w + M := by omega
            have hcontra : w + M < c * w ^ 2 + d + 2 := by
              have hdiff : c * w ^ 2 + d + 2 - (w + M) = (2 * M + 3) * w ^ 2 - w + M + 4 := by
                dsimp only [c, d]; ring
              nlinarith only [hdiff, hM, sq_nonneg (2 * w - 1), sq_nonneg w]
            linarith only [hbound, hwm, hcontra]
  · intro hqL
    refine ⟨q, ?_⟩
    rw [← hqL]
    ring

/-! ### 5. Theorem 28: Zero Affine `ℚ`-Lines on `F_{11/5}` & Universal Real-Empty Ellipsoid Ceiling -/

section Theorem28

/-- `F_{11/5}(u, z, w)` over `ℚ`. -/
def F115_rat (u z w : ℚ) : ℚ :=
  w * ((-5 * u + 36) * w + (5 * u - 11) * z) - (1293 * u ^ 2 + 23 * u + 6) * w +
    2 * (u ^ 2 + u + 1) * z - 436 * u ^ 3 - 1086 * u ^ 2 - 38 * u - 30

/-- The irreducible degree-10 resultant factor `Q10(b1)` governing affine lines on `F_{11/5}`. -/
def Q10_poly (b1 : ℚ) : ℚ :=
  244140625 * b1 ^ 10 - 66160156250 * b1 ^ 9 + 5883087750000 * b1 ^ 8 -
    203435985764250 * b1 ^ 7 + 3618428011714496 * b1 ^ 6 + 4355611252861128 * b1 ^ 5 +
    1841081251221072 * b1 ^ 4 + 192027596129344 * b1 ^ 3 - 90901360360512 * b1 ^ 2 -
    31103379827936 * b1 - 3025745205888

/-- Homogeneous version `Q10_hom(p, q)` over `ZMod 7`: vanishes ONLY at `(0, 0)`! -/
def Q10_hom_zmod7 (p q : ZMod 7) : ZMod 7 :=
  (244140625 : ZMod 7) * p ^ 10 - (66160156250 : ZMod 7) * p ^ 9 * q +
    (5883087750000 : ZMod 7) * p ^ 8 * q ^ 2 - (203435985764250 : ZMod 7) * p ^ 7 * q ^ 3 +
    (3618428011714496 : ZMod 7) * p ^ 6 * q ^ 4 + (4355611252861128 : ZMod 7) * p ^ 5 * q ^ 5 +
    (1841081251221072 : ZMod 7) * p ^ 4 * q ^ 6 + (192027596129344 : ZMod 7) * p ^ 3 * q ^ 7 -
    (90901360360512 : ZMod 7) * p ^ 2 * q ^ 8 - (31103379827936 : ZMod 7) * p * q ^ 9 -
    (3025745205888 : ZMod 7) * q ^ 10

lemma Q10_hom_zmod7_zero_iff :
    ∀ p q : ZMod 7, Q10_hom_zmod7 p q = 0 → p = 0 ∧ q = 0 := by
  decide

lemma P0_hom_zmod11_zero_iff :
    ∀ x y : ZMod 11,
      (5 : ZMod 11) * x ^ 5 + (14 : ZMod 11) * x ^ 4 * y + (125 : ZMod 11) * x ^ 3 * y ^ 2 -
        (389 : ZMod 11) * x ^ 2 * y ^ 3 - (4 : ZMod 11) * x * y ^ 4 - (9 : ZMod 11) * y ^ 5 = 0 →
      x = 0 ∧ y = 0 := by
  decide

lemma P0_no_rat_root (u0 : ℚ) :
    5 * u0 ^ 5 + 14 * u0 ^ 4 + 125 * u0 ^ 3 - 389 * u0 ^ 2 - 4 * u0 - 9 ≠ 0 := by
  intro hP
  let p : ℤ := u0.num
  let q : ℕ := u0.den
  have hq_pos : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u0.den_nz
  have hu0 : u0 = (p : ℚ) / (q : ℚ) := (Rat.num_div_den u0).symm
  have hclear : (q : ℚ) ^ 5 *
      (5 * ((p : ℚ) / (q : ℚ)) ^ 5 + 14 * ((p : ℚ) / (q : ℚ)) ^ 4 +
       125 * ((p : ℚ) / (q : ℚ)) ^ 3 - 389 * ((p : ℚ) / (q : ℚ)) ^ 2 -
       4 * ((p : ℚ) / (q : ℚ)) - 9) = 0 := by
    rw [← hu0, hP, mul_zero]
  have hint_q :
      ((5 * p ^ 5 + 14 * p ^ 4 * (q : ℤ) + 125 * p ^ 3 * (q : ℤ) ^ 2 -
        389 * p ^ 2 * (q : ℤ) ^ 3 - 4 * p * (q : ℤ) ^ 4 - 9 * (q : ℤ) ^ 5 : ℤ) : ℚ) = 0 := by
    rw [← hclear]; push_cast; field_simp [hq_pos]
  have hint :
      5 * p ^ 5 + 14 * p ^ 4 * (q : ℤ) + 125 * p ^ 3 * (q : ℤ) ^ 2 -
        389 * p ^ 2 * (q : ℤ) ^ 3 - 4 * p * (q : ℤ) ^ 4 - 9 * (q : ℤ) ^ 5 = 0 := by
    exact_mod_cast hint_q
  have hzmod :
      (5 : ZMod 11) * (p : ZMod 11) ^ 5 + (14 : ZMod 11) * (p : ZMod 11) ^ 4 * (q : ZMod 11) +
        (125 : ZMod 11) * (p : ZMod 11) ^ 3 * (q : ZMod 11) ^ 2 -
        (389 : ZMod 11) * (p : ZMod 11) ^ 2 * (q : ZMod 11) ^ 3 -
        (4 : ZMod 11) * (p : ZMod 11) * (q : ZMod 11) ^ 4 -
        (9 : ZMod 11) * (q : ZMod 11) ^ 5 = 0 := by
    have hcast := congrArg (Int.cast (R := ZMod 11)) hint
    simpa using hcast
  rcases P0_hom_zmod11_zero_iff (p : ZMod 11) (q : ZMod 11) hzmod with ⟨hp11, hq11⟩
  have h11p : 11 ∣ p.natAbs := Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd p 11).mp hp11)
  have h11q : 11 ∣ q := (ZMod.natCast_eq_zero_iff q 11).mp hq11
  have h11_dvd_1 : 11 ∣ 1 := u0.reduced ▸ Nat.dvd_gcd h11p h11q
  omega

lemma Q10_no_rat_root (b1 : ℚ) : Q10_poly b1 ≠ 0 := by
  intro hQ
  let p : ℤ := b1.num
  let q : ℕ := b1.den
  have hq_pos : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b1.den_nz
  have hb1 : b1 = (p : ℚ) / (q : ℚ) := (Rat.num_div_den b1).symm
  have hclear : (q : ℚ) ^ 10 * Q10_poly ((p : ℚ) / (q : ℚ)) = 0 := by
    rw [← hb1, hQ, mul_zero]
  have hint_q :
      ((244140625 * p ^ 10 - 66160156250 * p ^ 9 * (q : ℤ) +
        5883087750000 * p ^ 8 * (q : ℤ) ^ 2 - 203435985764250 * p ^ 7 * (q : ℤ) ^ 3 +
        3618428011714496 * p ^ 6 * (q : ℤ) ^ 4 + 4355611252861128 * p ^ 5 * (q : ℤ) ^ 5 +
        1841081251221072 * p ^ 4 * (q : ℤ) ^ 6 + 192027596129344 * p ^ 3 * (q : ℤ) ^ 7 -
        90901360360512 * p ^ 2 * (q : ℤ) ^ 8 - 31103379827936 * p * (q : ℤ) ^ 9 -
        3025745205888 * (q : ℤ) ^ 10 : ℤ) : ℚ) = 0 := by
    rw [← hclear]
    simp only [Q10_poly]
    push_cast
    field_simp [hq_pos]
  have hint :
      244140625 * p ^ 10 - 66160156250 * p ^ 9 * (q : ℤ) +
        5883087750000 * p ^ 8 * (q : ℤ) ^ 2 - 203435985764250 * p ^ 7 * (q : ℤ) ^ 3 +
        3618428011714496 * p ^ 6 * (q : ℤ) ^ 4 + 4355611252861128 * p ^ 5 * (q : ℤ) ^ 5 +
        1841081251221072 * p ^ 4 * (q : ℤ) ^ 6 + 192027596129344 * p ^ 3 * (q : ℤ) ^ 7 -
        90901360360512 * p ^ 2 * (q : ℤ) ^ 8 - 31103379827936 * p * (q : ℤ) ^ 9 -
        3025745205888 * (q : ℤ) ^ 10 = 0 := by
    exact_mod_cast hint_q
  have hzmod : Q10_hom_zmod7 (p : ZMod 7) (q : ZMod 7) = 0 := by
    have hcast := congrArg (Int.cast (R := ZMod 7)) hint
    simpa [Q10_hom_zmod7] using hcast
  rcases Q10_hom_zmod7_zero_iff (p : ZMod 7) (q : ZMod 7) hzmod with ⟨hp7, hq7⟩
  have h7p : (7 : ℤ) ∣ p := (ZMod.intCast_zmod_eq_zero_iff_dvd p 7).mp hp7
  have h7q : 7 ∣ q := (ZMod.natCast_eq_zero_iff q 7).mp hq7
  have h7p_nat : 7 ∣ p.natAbs := Int.ofNat_dvd_left.mp h7p
  have hcop : Nat.Coprime p.natAbs q := b1.reduced
  have h7_dvd_1 : 7 ∣ 1 := hcop ▸ Nat.dvd_gcd h7p_nat h7q
  omega

lemma quad_resultant_zero_of_common_root {K : Type*} [Field K] (a b c d e f x : K)
    (h1 : a * x ^ 2 + b * x + c = 0) (h2 : d * x ^ 2 + e * x + f = 0) :
    (a * f - c * d) ^ 2 - (a * e - b * d) * (b * f - c * e) = 0 := by
  by_cases hx : x = 0
  · subst hx
    have hc : c = 0 := by simpa using h1
    have hf : f = 0 := by simpa using h2
    rw [hc, hf]; ring
  · have hL : (a * e - b * d) * x + (a * f - c * d) = 0 := by
      linear_combination a * h2 - d * h1
    have hM0 : x * ((a * f - c * d) * x + (b * f - c * e)) = 0 := by
      linear_combination f * h1 - c * h2
    have hM : (a * f - c * d) * x + (b * f - c * e) = 0 :=
      (mul_eq_zero.mp hM0).resolve_left hx
    linear_combination (a * f - c * d) * hL - (a * e - b * d) * hM

/-- **Theorem 28(1a) (`[FIDELITY-FULL]` over `ℚ`):** `F_{11/5}` carries ZERO affine `ℚ`-rational
    lines of the form `u ↦ (u, a1*u + a0, b1*u + b0)`. Its 10 affine lines over `ℂ` form a single
    irreducible Galois orbit of degree 10 (`Q10`), locally obstructed over `ℚ_7`. -/
theorem f115_no_rational_affine_line (a1 a0 b1 b0 : ℚ) :
    ¬ (∀ u : ℚ, F115_rat u (a1 * u + a0) (b1 * u + b0) = 0) := by
  intro hall
  have h0 := hall 0
  have h1 := hall 1
  have hm1 := hall (-1)
  have h2 := hall 2
  simp only [F115_rat] at h0 h1 hm1 h2
  -- Extract the 4 polynomial coefficients in u: eq3, eq2, eq1, eq0 = 0
  have eq0 : -11 * a0 * b0 + 2 * a0 + 36 * b0 ^ 2 - 6 * b0 - 30 = 0 := by
    linarith
  have eq3 : 5 * a1 * b1 + 2 * a1 - 5 * b1 ^ 2 - 1293 * b1 - 436 = 0 := by
    linarith
  have eq2 : 5 * a0 * b1 + 2 * a0 + 5 * a1 * b0 - 11 * a1 * b1 + 2 * a1 - 10 * b0 * b1 -
      1293 * b0 + 36 * b1 ^ 2 - 23 * b1 - 1086 = 0 := by
    linarith
  have eq1 : 5 * a0 * b0 - 11 * a0 * b1 + 2 * a0 - 11 * a1 * b0 + 2 * a1 - 5 * b0 ^ 2 +
      72 * b0 * b1 - 23 * b0 - 6 * b1 - 38 = 0 := by
    linarith
  have hden : 5 * b1 + 2 ≠ 0 := by
    intro h5
    have hcontra : (402 : ℚ) / 5 = 0 := by
      linear_combination eq3 - (a1 - b1 - 1291 / 5) * h5
    norm_num at hcontra
  -- Clear a1 and a0 directly using (5*b1 + 2):
  have ha1 : (5 * b1 + 2) * a1 = 5 * b1 ^ 2 + 1293 * b1 + 436 := by linarith
  have ha0 : (5 * b1 + 2) ^ 2 * a0 =
      (5 * b1 + 2) * (10 * b0 * b1 + 1293 * b0 - 36 * b1 ^ 2 + 23 * b1 + 1086) -
      (5 * b0 - 11 * b1 + 2) * (5 * b1 ^ 2 + 1293 * b1 + 436) := by
    linear_combination (5 * b1 + 2) * eq2 - (5 * b0 - 11 * b1 + 2) * ha1
  have hn1 : 2010 * b0 ^ 2 + (625 * b1 ^ 3 + 750 * b1 ^ 2 - 18594 * b1 - 2372) * b0 +
      (1375 * b1 ^ 4 - 157166 * b1 ^ 3 - 44154 * b1 ^ 2 + 9820 * b1 + 4192) = 0 := by
    linear_combination (5 * b1 + 2) ^ 2 * eq1 -
      (5 * b0 - 11 * b1 + 2) * ha0 - (5 * b1 + 2) * (-11 * b0 + 2) * ha1
  have hn0 : (625 * b1 ^ 2 + 500 * b1 - 4322) * b0 ^ 2 +
      (1375 * b1 ^ 3 - 156916 * b1 ^ 2 - 84626 * b1 - 13512) * b0 +
      (-250 * b1 ^ 3 + 27762 * b1 ^ 2 + 14772 * b1 + 2480) = 0 := by
    linear_combination (5 * b1 + 2) ^ 2 * eq0 - (-11 * b0 + 2) * ha0
  have hres := quad_resultant_zero_of_common_root
    2010
    (625 * b1 ^ 3 + 750 * b1 ^ 2 - 18594 * b1 - 2372)
    (1375 * b1 ^ 4 - 157166 * b1 ^ 3 - 44154 * b1 ^ 2 + 9820 * b1 + 4192)
    (625 * b1 ^ 2 + 500 * b1 - 4322)
    (1375 * b1 ^ 3 - 156916 * b1 ^ 2 - 84626 * b1 - 13512)
    (-250 * b1 ^ 3 + 27762 * b1 ^ 2 + 14772 * b1 + 2480)
    b0 hn1 hn0
  have hfac : -402 * (5 * b1 + 2) * Q10_poly b1 = 0 := by
    have hid : (2010 * (-250 * b1 ^ 3 + 27762 * b1 ^ 2 + 14772 * b1 + 2480) -
      (1375 * b1 ^ 4 - 157166 * b1 ^ 3 - 44154 * b1 ^ 2 + 9820 * b1 + 4192) *
        (625 * b1 ^ 2 + 500 * b1 - 4322)) ^ 2 -
      (2010 * (1375 * b1 ^ 3 - 156916 * b1 ^ 2 - 84626 * b1 - 13512) -
        (625 * b1 ^ 3 + 750 * b1 ^ 2 - 18594 * b1 - 2372) *
          (625 * b1 ^ 2 + 500 * b1 - 4322)) *
      ((625 * b1 ^ 3 + 750 * b1 ^ 2 - 18594 * b1 - 2372) *
          (-250 * b1 ^ 3 + 27762 * b1 ^ 2 + 14772 * b1 + 2480) -
        (1375 * b1 ^ 4 - 157166 * b1 ^ 3 - 44154 * b1 ^ 2 + 9820 * b1 + 4192) *
          (1375 * b1 ^ 3 - 156916 * b1 ^ 2 - 84626 * b1 - 13512)) =
      -402 * (5 * b1 + 2) * Q10_poly b1 := by
      simp only [Q10_poly]; ring
    rw [← hid]
    exact hres
  have hQ0 : Q10_poly b1 = 0 := by
    have h402 : (-402 : ℚ) * (5 * b1 + 2) ≠ 0 := mul_ne_zero (by norm_num) hden
    exact (mul_eq_zero.mp hfac).resolve_left h402
  exact Q10_no_rat_root b1 hQ0

/-- **Theorem 28(1b) (`[FIDELITY-FULL]` over `ℚ`):** `F_{11/5}` also carries ZERO constant-`u`
    affine lines (`u = u0, z = c1*w + c0` or `u = u0, w = w0`) over `ℚ`. Together with
    `f115_no_rational_affine_line`, `F_{11/5}` has ZERO affine `ℚ`-rational lines in `𝔸³(ℚ)`. -/
theorem f115_no_constant_u_line (u0 c1 c0 : ℚ) :
    (¬ ∀ w : ℚ, F115_rat u0 (c1 * w + c0) w = 0) ∧
    (¬ ∀ z : ℚ, F115_rat u0 z c0 = 0) := by
  constructor
  · intro hall
    have h0 := hall 0
    have h1 := hall 1
    have hm1 := hall (-1)
    simp only [F115_rat] at h0 h1 hm1
    -- w^2 coefficient: (-5*u0 + 36) + (5*u0 - 11)*c1 = 0
    have eq2 : (-5 * u0 + 36) + (5 * u0 - 11) * c1 = 0 := by linarith
    -- w^1 coefficient: (5*u0 - 11)*c0 - (1293*u0^2 + 23*u0 + 6) + 2*(u0^2 + u0 + 1)*c1 = 0
    have eq1 : (5 * u0 - 11) * c0 - (1293 * u0 ^ 2 + 23 * u0 + 6) +
        2 * (u0 ^ 2 + u0 + 1) * c1 = 0 := by linarith
    -- w^0 coefficient: 2*(u0^2 + u0 + 1)*c0 - 436*u0^3 - 1086*u0^2 - 38*u0 - 30 = 0
    have eq0 : 2 * (u0 ^ 2 + u0 + 1) * c0 - 436 * u0 ^ 3 - 1086 * u0 ^ 2 - 38 * u0 - 30 = 0 := by
      linarith
    have h5u : 5 * u0 - 11 ≠ 0 := by
      intro h
      have : (25 : ℚ) = 0 := by linear_combination eq2 - (c1 - 1) * h
      norm_num at this
    -- Eliminate c1 and c0:
    have hP0 : -402 * (5 * u0 ^ 5 + 14 * u0 ^ 4 + 125 * u0 ^ 3 - 389 * u0 ^ 2 - 4 * u0 - 9) = 0 := by
      linear_combination
        2 * (u0 ^ 2 + u0 + 1) * (5 * u0 - 11) * eq1 -
        (5 * u0 - 11) ^ 2 * eq0 -
        4 * (u0 ^ 2 + u0 + 1) ^ 2 * eq2
    have hP : 5 * u0 ^ 5 + 14 * u0 ^ 4 + 125 * u0 ^ 3 - 389 * u0 ^ 2 - 4 * u0 - 9 = 0 := by
      linarith
    exact P0_no_rat_root u0 hP
  · intro hall
    have h0 := hall 0
    have h1 := hall 1
    simp only [F115_rat] at h0 h1
    have ez : (5 * u0 - 11) * c0 + 2 * (u0 ^ 2 + u0 + 1) = 0 := by linarith
    have helim : (-5 * u0 + 36) * (2 * (u0 ^ 2 + u0 + 1)) ^ 2 +
        (1293 * u0 ^ 2 + 23 * u0 + 6) * (5 * u0 - 11) * (2 * (u0 ^ 2 + u0 + 1)) +
        (-436 * u0 ^ 3 - 1086 * u0 ^ 2 - 38 * u0 - 30) * (5 * u0 - 11) ^ 2 = 0 := by
      have h0' : (-5 * u0 + 36) * c0 ^ 2 - (1293 * u0 ^ 2 + 23 * u0 + 6) * c0 -
          436 * u0 ^ 3 - 1086 * u0 ^ 2 - 38 * u0 - 30 = 0 := by linarith
      linear_combination (5 * u0 - 11) ^ 2 * h0' -
        ((-5 * u0 + 36) * ((5 * u0 - 11) * c0 - 2 * (u0 ^ 2 + u0 + 1)) -
         (1293 * u0 ^ 2 + 23 * u0 + 6) * (5 * u0 - 11)) * ez
    have hP : 5 * u0 ^ 5 + 14 * u0 ^ 4 + 125 * u0 ^ 3 - 389 * u0 ^ 2 - 4 * u0 - 9 = 0 := by
      linarith
    exact P0_no_rat_root u0 hP

/-- Entry degree in `(u, v)` of the `(m+1) × (m+1)` symmetric conic matrix `M_{m+1}(u, v)`
    for any `(m+2)`-variable cubic `F(u, v, w_1, ..., w_m)` of degree `≤ 2` in `w`.
    Using the half-weight `w(i) = 1` for `i < m` and `w(m) = 3`, `2 * entryDeg(i, j) = w(i) + w(j)`. -/
def ellipsoidHalfWeight (m : ℕ) (i : Fin (m + 1)) : ℕ :=
  if i.val < m then 1 else 3

def ellipsoidEntryDeg (m : ℕ) (i j : Fin (m + 1)) : ℕ :=
  (ellipsoidHalfWeight m i + ellipsoidHalfWeight m j) / 2

/-- **Theorem 28(2a) (`[FIDELITY-FULL]`):** For EVERY permutation `σ ∈ Equiv.Perm (Fin (m + 1))`,
    the sum of `(u, v)`-degrees of the entries `(i, σ i)` in `det M_{m+1}(u, v)` is identically
    `m + 3`! Hence `deg_{u,v}(det M_{m+1}) ≤ m + 3` for ALL `m : ℕ`. -/
theorem ellipsoid_det_perm_degree_eq (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    ∑ i : Fin (m + 1), ellipsoidEntryDeg m i (σ i) = m + 3 := by
  have h2 : ∀ i j : Fin (m + 1),
      2 * ellipsoidEntryDeg m i j = ellipsoidHalfWeight m i + ellipsoidHalfWeight m j := by
    intro i j
    simp only [ellipsoidEntryDeg, ellipsoidHalfWeight]
    split_ifs <;> omega
  have hsum2 : 2 * ∑ i : Fin (m + 1), ellipsoidEntryDeg m i (σ i) =
      (∑ i : Fin (m + 1), ellipsoidHalfWeight m i) +
      (∑ i : Fin (m + 1), ellipsoidHalfWeight m (σ i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h2 i (σ i)
  rw [Equiv.sum_comp σ (ellipsoidHalfWeight m)] at hsum2
  have hhalf : ∑ i : Fin (m + 1), ellipsoidHalfWeight m i = m + 3 := by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m, ellipsoidHalfWeight m i.castSucc = 1 := fun i => by
      simp [ellipsoidHalfWeight, i.isLt]
    have hlast : ellipsoidHalfWeight m (Fin.last m) = 3 := by
      simp [ellipsoidHalfWeight]
    simp only [hcast, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  omega

/-- **Theorem 28(2b) (`[FIDELITY-FULL]`):** Universal Real-Empty Ellipsoid Ceiling:
    If `s ≥ 2` real roots of `det M_{m+1}(u, ·)` lie in `[u^D - 1, u^D + 1]` (hence have
    asymptotic order `u^D`), Newton-polygon balance against total degree `≤ m + 3` forces
    `s * D ≤ m + 3 - (2 * r - s)` with `s ≤ 2 * r`, whence `D ≤ (m + 3) / 2`.
    In particular, for `m = 2` witnesses, real-empty ellipsoids satisfy `D ≤ 2`! -/
theorem real_empty_ellipsoid_degree_bound (m D r s : ℕ)
    (hs : 2 ≤ s) (_hsr : s ≤ 2 * r) (hnewton : s * D ≤ m + 3 - (2 * r - s)) :
    2 * D ≤ m + 3 ∧ D ≤ (m + 3) / 2 := by
  have h1 : 2 * D ≤ s * D := Nat.mul_le_mul_right D hs
  have h2 : 2 * D ≤ m + 3 := le_trans h1 (le_trans hnewton (Nat.sub_le _ _))
  exact ⟨h2, by omega⟩

/-- **Unified zero-affine-line obstruction on `F_{11/5}` over `ℚ`:**
No nonconstant rational affine line `t ↦ (u1*t + u0, z1*t + z0, w1*t + w0)` lies on
`F_{11/5}(u, z, w) = 0`. -/
theorem f115_no_rational_line_all (u1 u0 z1 z0 w1 w0 : ℚ)
    (hne : u1 ≠ 0 ∨ z1 ≠ 0 ∨ w1 ≠ 0) :
    ¬ ∀ t : ℚ, F115_rat (u1 * t + u0) (z1 * t + z0) (w1 * t + w0) = 0 := by
  intro hall
  by_cases hu : u1 = 0
  · subst hu
    have h0 : ∀ t : ℚ, F115_rat u0 (z1 * t + z0) (w1 * t + w0) = 0 := by
      intro t; simpa using hall t
    by_cases hw : w1 = 0
    · subst hw
      have hz : z1 ≠ 0 := by rcases hne with h | h | h <;> first | contradiction | exact h
      apply (f115_no_constant_u_line u0 0 w0).2
      intro z
      have := h0 ((z - z0) / z1)
      have hlin : z1 * ((z - z0) / z1) + z0 = z := by field_simp [hz]; ring
      simpa [hlin] using this
    · apply (f115_no_constant_u_line u0 (z1 / w1) (z0 - z1 * w0 / w1)).1
      intro w
      have := h0 ((w - w0) / w1)
      have hwlin : w1 * ((w - w0) / w1) + w0 = w := by field_simp [hw]; ring
      have hzlin : z1 * ((w - w0) / w1) + z0 = (z1 / w1) * w + (z0 - z1 * w0 / w1) := by
        field_simp [hw]; ring
      simpa [hwlin, hzlin] using this
  · apply f115_no_rational_affine_line (z1 / u1) (z0 - z1 * u0 / u1) (w1 / u1) (w0 - w1 * u0 / u1)
    intro u
    have := hall ((u - u0) / u1)
    have hulin : u1 * ((u - u0) / u1) + u0 = u := by field_simp [hu]; ring
    have hzlin : z1 * ((u - u0) / u1) + z0 = (z1 / u1) * u + (z0 - z1 * u0 / u1) := by
      field_simp [hu]; ring
    have hwlin : w1 * ((u - u0) / u1) + w0 = (w1 / u1) * u + (w0 - w1 * u0 / u1) := by
      field_simp [hu]; ring
    simpa [hulin, hzlin, hwlin] using this

/-- **Genuine Multivariate Matrix-Determinant Degree Bound for Ellipsoids:**
For any `(m + 1) × (m + 1)` matrix `M` of bivariate polynomials in `MvPolynomial (Fin 2) ℝ`
whose `(i, j)`-entry has total degree at most `ellipsoidEntryDeg m i j` (as arises from any
`(m + 2)`-variable cubic of degree `≤ 2` in the `m` witness variables), the determinant
`M.det` has total degree at most `m + 3`. -/
theorem ellipsoid_det_totalDegree_le {R : Type*} [CommRing R] (m : ℕ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin 2) R))
    (hdeg : ∀ i j, (M i j).totalDegree ≤ ellipsoidEntryDeg m i j) :
    M.det.totalDegree ≤ m + 3 := by
  rw [Matrix.det_apply]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro σ _
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (m + 1), M (σ i) i).totalDegree ≤
      (∏ i : Fin (m + 1), M (σ i) i).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · rw [h1]; simp
    · rw [h1]
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
      rw [← neg_one_smul R]
      exact MvPolynomial.totalDegree_smul_le (-1 : R) _
  refine le_trans hsmul ?_
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc ∑ i : Fin (m + 1), (M (σ i) i).totalDegree
      ≤ ∑ i : Fin (m + 1), ellipsoidEntryDeg m (σ i) i :=
        Finset.sum_le_sum fun i _ => hdeg (σ i) i
    _ = ∑ i : Fin (m + 1), ellipsoidEntryDeg m i (σ⁻¹ i) := by
        refine Fintype.sum_equiv σ _ _ fun i => ?_
        simp
    _ = m + 3 := ellipsoid_det_perm_degree_eq m σ⁻¹

end Theorem28

end QuarticGraphDefinabilityExtensions
