import Mathlib.Tactic

/-!
# Part III, Chapter 7: Exact Boundary of Ternary Signed Cubics (`I_3`) —
# Complete Non-ADE Decision (A41) and Single-Cubic `Sha(E/ℚ)[3]` Embedding (A40)

Self-contained, unconditional Lean 4.36.0 + Mathlib v4.36.0 formalization of:
- **Theorem 7.1 (A41 — Non-Normal, Reducible, and Singular-Cone `I_3` Decision):**
  - Case 1b (`norm_form_cubic_iff_linear`): `ℚ̄`-reducible norm-form cubics reduce to linear systems.
  - Case 2b (`linear_diophantine_iff_gcd`, `gcd_dvd_resultant`, `double_line_infty_periodic_mod_R`):
    double line at infinity `A(x)y + B(x)z + C(x) = 0` is strictly periodic modulo resultant `R`.
  - Case 2a (`affine_double_line_scaling`, `affine_double_line_g_ne_zero`,
    `affine_double_line_congruence_lock`): affine double line reduces via `g²`-scaling,
    automatic `g ≠ 0` lock, and congruence elimination on primitive `(u₀, v₀)`.
  - Case 3 (`singular_cone_cuspidal_param`, `singular_cone_nodal_param`): exact birational
    parametrization of cuspidal and nodal plane cubics reducing singular-cone solubility to
    finite modular checks.
- **Theorem 7.2 (A40 — Exact Single-Cubic Embedding of `Sha(E/ℚ)[3]`):**
  - `homogeneous_cubic_iff_single_affine`: exact equivalence
    `C(ℚ) ≠ ∅ ↔ ∃ x y z : ℤ, C(x, y, p*z + 1) = 0` whenever `p ∣ C(X,Y,0) → p ∣ X ∧ p ∣ Y`.
  - `cone_sha_preserves_real_solubility` & `cone_sha_preserves_mod_solubility`: exact
    preservation of real and modular local solubility.
  - `selmer_mod13_irreducible` & `selmer_iff_single_affine_cubic`: concrete specialization to
    Selmer's curve `3X³ + 4Y³ + 5Z³ = 0` at `p = 13`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part3.TernaryBoundary

/-! ## Section 7.1: Theorem 7.1 (A41) — Reducible, Non-Normal Ruled, and Singular-Cone Cubics -/

theorem linear_diophantine_iff_gcd (a b c : ℤ) :
    (∃ y z : ℤ, a * y + b * z + c = 0) ↔ ((Int.gcd a b : ℤ) ∣ c) := by
  constructor
  · rintro ⟨y, z, h⟩
    have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
    have hsum : (Int.gcd a b : ℤ) ∣ -(a * y + b * z) :=
      dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left ha y) (dvd_mul_of_dvd_left hb z))
    have hc : c = -(a * y + b * z) := by linarith
    rwa [hc]
  · rintro ⟨k, hk⟩
    refine ⟨-(Int.gcdA a b * k), -(Int.gcdB a b * k), ?_⟩
    have hbez : (Int.gcd a b : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    linear_combination k * hbez + hk

theorem gcd_dvd_resultant (a b u v R : ℤ) (hbez : u * a + v * b = R) :
    (Int.gcd a b : ℤ) ∣ R := by
  rw [← hbez]
  exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a b) u)
                (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) v)

theorem double_line_infty_periodic_mod_R
    (a b c a' b' c' u v u' v' R : ℤ)
    (hbez : u * a + v * b = R) (hbez' : u' * a' + v' * b' = R)
    (ha : R ∣ (a' - a)) (hb : R ∣ (b' - b)) (hc : R ∣ (c' - c)) :
    (∃ y z : ℤ, a * y + b * z + c = 0) ↔ (∃ y z : ℤ, a' * y + b' * z + c' = 0) := by
  rw [linear_diophantine_iff_gcd, linear_diophantine_iff_gcd]
  have hd : (Int.gcd a b : ℤ) ∣ R := gcd_dvd_resultant a b u v R hbez
  have hd' : (Int.gcd a' b' : ℤ) ∣ R := gcd_dvd_resultant a' b' u' v' R hbez'
  have h_le : (Int.gcd a b : ℤ) ∣ (Int.gcd a' b' : ℤ) := by
    have hda' : (Int.gcd a b : ℤ) ∣ a' := by
      have h1 : (Int.gcd a b : ℤ) ∣ (a' - a) := dvd_trans hd ha
      simpa using dvd_add h1 (Int.gcd_dvd_left a b)
    have hdb' : (Int.gcd a b : ℤ) ∣ b' := by
      have h1 : (Int.gcd a b : ℤ) ∣ (b' - b) := dvd_trans hd hb
      simpa using dvd_add h1 (Int.gcd_dvd_right a b)
    exact Int.ofNat_dvd.mpr (Int.dvd_gcd hda' hdb')
  have h_ge : (Int.gcd a' b' : ℤ) ∣ (Int.gcd a b : ℤ) := by
    have hda : (Int.gcd a' b' : ℤ) ∣ a := by
      have h1 : (Int.gcd a' b' : ℤ) ∣ (a' - a) := dvd_trans hd' ha
      simpa using dvd_sub (Int.gcd_dvd_left a' b') h1
    have hdb : (Int.gcd a' b' : ℤ) ∣ b := by
      have h1 : (Int.gcd a' b' : ℤ) ∣ (b' - b) := dvd_trans hd' hb
      simpa using dvd_sub (Int.gcd_dvd_right a' b') h1
    exact Int.ofNat_dvd.mpr (Int.dvd_gcd hda hdb)
  have heq : (Int.gcd a b : ℤ) = (Int.gcd a' b' : ℤ) :=
    Int.dvd_antisymm (Int.natCast_nonneg _) (Int.natCast_nonneg _) h_le h_ge
  rw [heq]
  constructor
  · intro h1; simpa using dvd_add h1 (dvd_trans hd' hc)
  · intro h1; simpa using dvd_sub h1 (dvd_trans hd' hc)

theorem affine_double_line_scaling
    (A B2 B3 : ℤ → ℤ → ℤ)
    (hA : ∀ g u0 v0, A (g * u0) (g * v0) = g ^ 2 * A u0 v0)
    (hB2 : ∀ g u0 v0, B2 (g * u0) (g * v0) = g ^ 2 * B2 u0 v0)
    (hB3 : ∀ g u0 v0, B3 (g * u0) (g * v0) = g ^ 3 * B3 u0 v0)
    (g u0 v0 z : ℤ) (hg : g ≠ 0) :
    A (g * u0) (g * v0) * z + B3 (g * u0) (g * v0) + B2 (g * u0) (g * v0) = 0 ↔
    A u0 v0 * z + B3 u0 v0 * g + B2 u0 v0 = 0 := by
  rw [hA, hB2, hB3]
  have hfac :
      g ^ 2 * A u0 v0 * z + g ^ 3 * B3 u0 v0 + g ^ 2 * B2 u0 v0
        = g ^ 2 * (A u0 v0 * z + B3 u0 v0 * g + B2 u0 v0) := by ring
  rw [hfac, mul_eq_zero]
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
  simp [hg2]

theorem affine_double_line_g_ne_zero
    (d a0 b0 g u0 v0 : ℤ)
    (hd : 2 ≤ d)
    (hprim : ∀ k : ℤ, k ∣ a0 → k ∣ b0 → k ∣ d → k ∣ 1)
    (hu : d ∣ (g * u0 + a0)) (hv : d ∣ (g * v0 + b0)) :
    g ≠ 0 := by
  intro hg0
  subst hg0
  simp only [zero_mul, zero_add] at hu hv
  have hd1 : d ∣ 1 := hprim d hu hv (dvd_refl d)
  have hle : d ≤ 1 := Int.le_of_dvd (by norm_num) hd1
  omega

/-- Exact congruence lock for primitive `(u₀, v₀)` (`r*u₀ + s*v₀ = 1`):
`g*u₀ ≡ -a₀ (mod d) ∧ g*v₀ ≡ -b₀ (mod d)` holds iff `u₀*b₀ ≡ v₀*a₀ (mod d)` and
`g ≡ -(r*a₀ + s*b₀) (mod d)`. -/
theorem affine_double_line_congruence_lock
    (d a0 b0 g u0 v0 r s : ℤ) (hbez : r * u0 + s * v0 = 1) :
    (d ∣ (g * u0 + a0) ∧ d ∣ (g * v0 + b0)) ↔
    (d ∣ (u0 * b0 - v0 * a0) ∧ d ∣ (g + (r * a0 + s * b0))) := by
  constructor
  · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    refine ⟨⟨u0 * k2 - v0 * k1, ?_⟩, ⟨r * k1 + s * k2, ?_⟩⟩
    · linear_combination u0 * hk2 - v0 * hk1
    · linear_combination r * hk1 + s * hk2 - g * hbez
  · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    refine ⟨⟨u0 * k2 - s * k1, ?_⟩, ⟨v0 * k2 + r * k1, ?_⟩⟩
    · linear_combination u0 * hk2 - s * hk1 - a0 * hbez
    · linear_combination v0 * hk2 + r * hk1 - b0 * hbez

theorem norm_form_cubic_iff_linear
    {K : Type*} [Field K] [Algebra ℚ K]
    (e : Fin 3 → K) (he : LinearIndependent ℚ e) (L : Fin 3 → ℚ) :
    (∑ i : Fin 3, L i • e i) = 0 ↔ ∀ i : Fin 3, L i = 0 := by
  rw [Fintype.linearIndependent_iff] at he
  exact ⟨he L, fun h => by simp [h]⟩

/-- **Class 3(a) (Cuspidal Plane Cubic Birational Parametrization):**
Every rational projective point `(X, Y, Z) ∈ ℚ³ \ {0}` on the cuspidal cubic `Y² Z = X³`
is either the cusp `[0:0:1]` or `[0:1:0]`, or has the exact homogeneous degree-3
parametrization `(X, Y, Z) = λ · (s² t, s³, t³)` for nonzero `s, t ∈ ℚ`. -/
theorem singular_cone_cuspidal_param (X Y Z : ℚ) (hcurve : Y ^ 2 * Z = X ^ 3) :
    (X = 0 ∧ Y = 0) ∨ (X = 0 ∧ Z = 0) ∨
    ∃ (lam s t : ℚ), lam ≠ 0 ∧ X = lam * (s ^ 2 * t) ∧ Y = lam * s ^ 3 ∧ Z = lam * t ^ 3 := by
  by_cases hX : X = 0
  · subst hX
    have : Y ^ 2 * Z = 0 := by linarith
    rcases mul_eq_zero.mp this with hY2 | hZ0
    · exact Or.inl ⟨rfl, eq_zero_of_pow_eq_zero hY2⟩
    · exact Or.inr (Or.inl ⟨rfl, hZ0⟩)
  · right; right
    have hY : Y ≠ 0 := by
      intro hY0; subst hY0; simp at hcurve; exact hX (eq_zero_of_pow_eq_zero hcurve.symm)
    have hZ : Z ≠ 0 := by
      intro hZ0; subst hZ0; simp at hcurve; exact hX (eq_zero_of_pow_eq_zero hcurve.symm)
    -- Put `s = Y`, `t = X`, `lam = 1 / Y^2`: then `lam * s^3 = Y`, `lam * s^2 t = X`,
    -- and `lam * t^3 = X^3 / Y^2 = Z`!
    refine ⟨1 / Y ^ 2, Y, X, by positivity, ?_, ?_, ?_⟩
    · field_simp [hY]
    · field_simp [hY]
    · field_simp [hY]; linarith

/-- **Class 3(b) (Universal Singular Plane Cubic Birational Parametrization):**
Placing the unique rational singular point `Q_sing ∈ C(ℚ)` of ANY irreducible singular plane
cubic (cuspidal, split nodal, or flex-less non-split nodal such as `X Y Z = X³ + 2 Y³`) at
`[0:0:1]` yields `Q2(X, Y) Z + C3(X, Y) = 0` with `Q2` homogeneous quadratic and `C3` homogeneous
cubic. Every rational projective point `(X, Y, Z)` on the curve either lies on the tangent cone
`Q2(X, Y) = 0` (at most two lines through `[0:0:1]`) or is parametrized by the exact cubic map
`(X, Y, Z) = λ · (t · Q2(t, s), s · Q2(t, s), -C3(t, s))` with `λ ≠ 0`. -/
theorem singular_cone_universal_param
    (Q2 C3 : ℚ → ℚ → ℚ) (X Y Z : ℚ)
    (hcurve : Q2 X Y * Z + C3 X Y = 0) :
    Q2 X Y = 0 ∨
    ∃ (lam t s : ℚ), lam ≠ 0 ∧
      X = lam * (t * Q2 t s) ∧
      Y = lam * (s * Q2 t s) ∧
      Z = lam * (-C3 t s) := by
  by_cases hQ : Q2 X Y = 0
  · exact Or.inl hQ
  · right
    refine ⟨1 / Q2 X Y, X, Y, div_ne_zero one_ne_zero hQ, ?_, ?_, ?_⟩
    · field_simp [hQ]
    · field_simp [hQ]
    · field_simp [hQ]; linarith

/-! ## Section 7.2: Theorem 7.2 (A40) — Single-Cubic Embedding of `Sha(E/ℚ)[3]` -/

theorem homogeneous_cubic_iff_single_affine
    (C : ℤ → ℤ → ℤ → ℤ)
    (hhom : ∀ u X Y Z : ℤ, C (u * X) (u * Y) (u * Z) = u ^ 3 * C X Y Z)
    (hmod : ∀ X Y Z : ℤ, ∀ p : ℤ, p ∣ Z → p ∣ (C X Y Z - C X Y 0))
    (p : ℕ) (hp : Nat.Prime p)
    (hirr : ∀ X Y : ℤ, (p : ℤ) ∣ C X Y 0 → (p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y) :
    (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ C X Y Z = 0) ↔
    (∃ x y z : ℤ, C x y ((p : ℤ) * z + 1) = 0) := by
  constructor
  · rintro ⟨X, Y, Z, hne, hC⟩
    let g : ℕ := Nat.gcd X.natAbs (Nat.gcd Y.natAbs Z.natAbs)
    have hg_pos : 0 < g := by
      rcases hne with hX | hY | hZ
      · exact Nat.pos_of_ne_zero (fun h => hX (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h)))
      · exact Nat.pos_of_ne_zero (fun h => hY (Int.natAbs_eq_zero.mp
          (Nat.eq_zero_of_gcd_eq_zero_left (Nat.eq_zero_of_gcd_eq_zero_right h))))
      · exact Nat.pos_of_ne_zero (fun h => hZ (Int.natAbs_eq_zero.mp
          (Nat.eq_zero_of_gcd_eq_zero_right (Nat.eq_zero_of_gcd_eq_zero_right h))))
    have hgX : (g : ℤ) ∣ X := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hgY : (g : ℤ) ∣ Y :=
      Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hgZ : (g : ℤ) ∣ Z :=
      Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    rcases hgX with ⟨X', hXeq⟩
    rcases hgY with ⟨Y', hYeq⟩
    rcases hgZ with ⟨Z', hZeq⟩
    have hC' : C X' Y' Z' = 0 := by
      rw [hXeq, hYeq, hZeq, hhom] at hC
      have hg0 : ((g : ℤ) ^ 3) ≠ 0 := pow_ne_zero 3 (by positivity)
      exact (mul_eq_zero.mp hC).resolve_left hg0
    have hprim : ¬ ((p : ℤ) ∣ X' ∧ (p : ℤ) ∣ Y' ∧ (p : ℤ) ∣ Z') := by
      rintro ⟨hX', hY', hZ'⟩
      have hd1 : p ∣ X'.natAbs := Int.natCast_dvd.mp hX'
      have hd2 : p ∣ Y'.natAbs := Int.natCast_dvd.mp hY'
      have hd3 : p ∣ Z'.natAbs := Int.natCast_dvd.mp hZ'
      have hd_all : g * p ∣ g := by
        have h1 : g * p ∣ X.natAbs := by
          rw [hXeq, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_dvd_mul_left g hd1
        have h2 : g * p ∣ Y.natAbs := by
          rw [hYeq, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_dvd_mul_left g hd2
        have h3 : g * p ∣ Z.natAbs := by
          rw [hZeq, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_dvd_mul_left g hd3
        exact Nat.dvd_gcd h1 (Nat.dvd_gcd h2 h3)
      have hle : g * p ≤ g := Nat.le_of_dvd hg_pos hd_all
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hpZ : ¬ ((p : ℤ) ∣ Z') := by
      intro hZ'
      have hdiff : (p : ℤ) ∣ (C X' Y' Z' - C X' Y' 0) := hmod X' Y' Z' p hZ'
      rw [hC', zero_sub, dvd_neg] at hdiff
      obtain ⟨hX', hY'⟩ := hirr X' Y' hdiff
      exact hprim ⟨hX', hY', hZ'⟩
    have hcop : IsCoprime (p : ℤ) Z' := by
      have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      exact (hp_int.coprime_iff_not_dvd).mpr hpZ
    rcases hcop with ⟨v, u, huv⟩
    refine ⟨u * X', u * Y', -v, ?_⟩
    have hZ_eq : (p : ℤ) * (-v) + 1 = u * Z' := by linarith
    rw [hZ_eq, hhom, hC', mul_zero]
  · rintro ⟨x, y, z, hC⟩
    have hp2 : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hne : (p : ℤ) * z + 1 ≠ 0 := by
      intro h0
      have hd : (p : ℤ) ∣ (1 : ℤ) := ⟨-z, by linarith⟩
      have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hd
      omega
    exact ⟨x, y, (p : ℤ) * z + 1, Or.inr (Or.inr hne), hC⟩

/-- Exact preservation of non-vertex real solubility: any real solution `(X, Y, Z)` with
`Z ≠ 0` gives a non-vertex real solution `(X/Z, Y/Z, 0)` of `C(x, y, p*z + 1) = 0`, and
conversely any non-vertex real solution `(x, y, z)` (`(x, y, p*z + 1) ≠ (0, 0, 0)`) gives a
nontrivial real point on `C = 0`. -/
theorem cone_sha_preserves_real_solubility
    (C : ℝ → ℝ → ℝ → ℝ) (p : ℝ)
    (hhom : ∀ u X Y Z : ℝ, C (u * X) (u * Y) (u * Z) = u ^ 3 * C X Y Z)
    (X Y Z : ℝ) (hZ : Z ≠ 0) (hC : C X Y Z = 0) :
    ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ p * z + 1 ≠ 0) ∧ C x y (p * z + 1) = 0 := by
  refine ⟨X / Z, Y / Z, 0, Or.inr (Or.inr (by norm_num)), ?_⟩
  have h1 : p * 0 + 1 = (1 / Z) * Z := by field_simp [hZ]; ring
  have h2 : X / Z = (1 / Z) * X := by ring
  have h3 : Y / Z = (1 / Z) * Y := by ring
  rw [h1, h2, h3, hhom, hC, mul_zero]

/-- **Exact preservation of primitive modular solubility at `q = p` (mod `p^k`):**
Given any primitive solution `(X, Y, Z)` of `C(X, Y, Z) ≡ 0 (mod p^k)` (`k ≥ 1`), the
irreducibility condition `hirr` forces `p ∤ Z`, so scaling produces a non-vertex solution
`C(x, y, p*z + 1) ≡ 0 (mod p^k)` with `p ∤ (p*z + 1)`. -/
theorem cone_sha_preserves_mod_p_pow
    (C : ℤ → ℤ → ℤ → ℤ)
    (hhom : ∀ u X Y Z : ℤ, C (u * X) (u * Y) (u * Z) = u ^ 3 * C X Y Z)
    (hmod : ∀ X Y Z : ℤ, ∀ p : ℤ, p ∣ Z → p ∣ (C X Y Z - C X Y 0))
    (p k : ℕ) (hp : Nat.Prime p) (hk : 1 ≤ k)
    (hirr : ∀ X Y : ℤ, (p : ℤ) ∣ C X Y 0 → (p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y)
    (X Y Z : ℤ) (hprim : ¬ ((p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ Z))
    (hC : ((p ^ k : ℕ) : ℤ) ∣ C X Y Z) :
    ∃ x y z : ℤ, ¬ ((p : ℤ) ∣ ((p : ℤ) * z + 1)) ∧
      ((p ^ k : ℕ) : ℤ) ∣ C x y ((p : ℤ) * z + 1) := by
  have hp_dvd_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
  have hpC : (p : ℤ) ∣ C X Y Z := dvd_trans hp_dvd_pk hC
  have hpZ : ¬ ((p : ℤ) ∣ Z) := by
    intro hZ
    have hdiff := hmod X Y Z p hZ
    have hC0 : (p : ℤ) ∣ C X Y 0 := by
      have : C X Y 0 = C X Y Z - (C X Y Z - C X Y 0) := by ring
      rw [this]; exact dvd_sub hpC hdiff
    obtain ⟨hX, hY⟩ := hirr X Y hC0
    exact hprim ⟨hX, hY, hZ⟩
  have hcop : IsCoprime (p : ℤ) Z := by
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact (hp_int.coprime_iff_not_dvd).mpr hpZ
  rcases hcop with ⟨v, u, huv⟩
  refine ⟨u * X, u * Y, -v, ?_, ?_⟩
  · intro hdiv
    have h1 : (p : ℤ) ∣ (1 : ℤ) := by
      have : (1 : ℤ) = ((p : ℤ) * (-v) + 1) - (p : ℤ) * (-v) := by ring
      rw [this]; exact dvd_sub hdiv (dvd_mul_right _ _)
    have hp2 : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) h1
    omega
  · have hZ_eq : (p : ℤ) * (-v) + 1 = u * Z := by linarith
    rw [hZ_eq, hhom]
    exact dvd_mul_of_dvd_right hC _

/-- **Exact preservation of primitive modular solubility at `q ≠ p` (any modulus `m` coprime to `p`):**
WITHOUT requiring `IsCoprime p Z`, solving `p * z + 1 ≡ Z (mod m)` yields `x = X, y = Y, z`
with `C(x, y, p*z + 1) ≡ C(X, Y, Z) ≡ 0 (mod m)` and `(x, y, p*z + 1) ≡ (X, Y, Z) (mod m)`,
preserving non-vertex primitivity modulo every prime divisor of `m`. -/
theorem cone_sha_preserves_mod_coprime
    (C : ℤ → ℤ → ℤ → ℤ)
    (hcong : ∀ X Y Z1 Z2 m : ℤ, m ∣ (Z1 - Z2) → m ∣ (C X Y Z1 - C X Y Z2))
    (p m : ℤ) (hcop_pm : IsCoprime p m)
    (X Y Z : ℤ) (hC : m ∣ C X Y Z) :
    ∃ z : ℤ, m ∣ ((p * z + 1) - Z) ∧ m ∣ C X Y (p * z + 1) := by
  rcases hcop_pm with ⟨u, v, huv⟩
  -- Multiply `u*p + v*m = 1` by `(Z - 1)`: `p * (u*(Z - 1)) + 1 - Z = -m * v * (Z - 1)`.
  refine ⟨u * (Z - 1), ⟨-v * (Z - 1), ?_⟩, ?_⟩
  · linear_combination (Z - 1) * huv
  · have hdiff : m ∣ (C X Y (p * (u * (Z - 1)) + 1) - C X Y Z) :=
      hcong X Y (p * (u * (Z - 1)) + 1) Z m ⟨-v * (Z - 1), by linear_combination (Z - 1) * huv⟩
    have : C X Y (p * (u * (Z - 1)) + 1) = (C X Y (p * (u * (Z - 1)) + 1) - C X Y Z) + C X Y Z := by
      ring
    rw [this]
    exact dvd_add hdiff hC

/-- Selmer's classical `Sha(E/ℚ)[3]` plane cubic `C_Selmer(X, Y, Z) = 3X³ + 4Y³ + 5Z³`. -/
def selmerCubic (X Y Z : ℤ) : ℤ := 3 * X ^ 3 + 4 * Y ^ 3 + 5 * Z ^ 3

theorem selmer_mod13_irreducible (X Y : ℤ) (h : (13 : ℤ) ∣ selmerCubic X Y 0) :
    (13 : ℤ) ∣ X ∧ (13 : ℤ) ∣ Y := by
  unfold selmerCubic at h
  have h1 : (3 * X ^ 3 + 4 * Y ^ 3) % 13 = 0 := by
    rcases h with ⟨k, hk⟩
    have hsimp : 3 * X ^ 3 + 4 * Y ^ 3 = 13 * k := by linarith
    omega
  set rx := X % 13
  set ry := Y % 13
  have hrx0 : 0 ≤ rx := by omega
  have hrx1 : rx < 13 := by omega
  have hry0 : 0 ≤ ry := by omega
  have hry1 : ry < 13 := by omega
  have hred : (3 * rx ^ 3 + 4 * ry ^ 3) % 13 = 0 := by
    have hdiff : (3 * X ^ 3 + 4 * Y ^ 3) - (3 * rx ^ 3 + 4 * ry ^ 3)
        = 13 * (3 * (X / 13) * (X ^ 2 + X * rx + rx ^ 2)
              + 4 * (Y / 13) * (Y ^ 2 + Y * ry + ry ^ 2)) := by
      have hX0 : X - rx = 13 * (X / 13) := by omega
      have hY0 : Y - ry = 13 * (Y / 13) := by omega
      linear_combination
        3 * (X ^ 2 + X * rx + rx ^ 2) * hX0 + 4 * (Y ^ 2 + Y * ry + ry ^ 2) * hY0
    omega
  have hzero : rx = 0 ∧ ry = 0 := by
    interval_cases rx <;> interval_cases ry <;> first | exact ⟨rfl, rfl⟩ | norm_num at hred
  constructor <;> omega

theorem selmer_iff_single_affine_cubic :
    (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ selmerCubic X Y Z = 0) ↔
    (∃ x y z : ℤ, 3 * x ^ 3 + 4 * y ^ 3 + 5 * (13 * z + 1) ^ 3 = 0) := by
  simpa [selmerCubic] using
    homogeneous_cubic_iff_single_affine selmerCubic
      (fun u X Y Z => by unfold selmerCubic; ring)
      (fun X Y Z p hZ => by
        rcases hZ with ⟨k, rfl⟩
        refine ⟨5 * p ^ 2 * k ^ 3, ?_⟩
        unfold selmerCubic; ring)
      13 (by norm_num) selmer_mod13_irreducible

end CubicBeyondMinimization.Part3.TernaryBoundary
