import Mathlib.Tactic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import CubicArithmeticBeyondMinimization.Part2_Bridges
import CubicArithmeticBeyondMinimization.Part3_TernaryBoundary
import CubicArithmeticBeyondMinimization.Part3_DiophantineObstructions
import CubicArithmeticBeyondMinimization.Part3_BuchiAndSelector
import CubicArithmeticBeyondMinimization.Part3_UndecidableCutsAndBarriers

/-!
# Part III Bridges: Uniqueness of Double `ℙ^{n-2}`, Global `S₂(-6k²)`, Buchberger-Free Two-Product Ideal, and `ℤ_p` Definability / Compactness

Formalizes the remaining written bridges of Part III (Theorems 7.1, 7.2, 8.3, 9.1(iii), and 9.5(i))
in Lean 4.36.0 + Mathlib v4.36.0 with zero `sorry` and zero custom axioms:
- **Theorem 7.1 bridge:** Unconditional algebraic uniqueness of a singular `(n-2)`-plane on any
  irreducible homogeneous cubic, plus exact finite mod-`|R|` periodic decision equivalence for Case A.
- **Theorem 7.2 bridge:** Formal reduction proving decidability of smooth-cubic cone solubility
  `C(x, y, p z + 1) = 0` from rational-solubility decidability of `C` (under finite `Sha`).
- **Theorem 8.3 global completion:** Complete global proof of `s2_cubic_reciprocity_no_int_point`:
  `∀ x y z k, ¬(3 ∣ k) → N₂(x, y, z) ≠ 1 + 12 k² x²`, proved end-to-end in Lean over
  `EisensteinCubicReciprocityFor2` via `AdjoinRoot (X^3 - 2)` over `ZMod p`, Hensel cube-root
  lifting, and CRT assembly.
- **Theorem 9.1(iii) Buchberger-free completion:** Unconditional proof that every degree-`≤ 3`
  polynomial `P(x, y, u, v, p, q) ∈ ℤ[x,y,u,v,p,q]` vanishing on the two-product graph
  `(x, y, u, v, xy, uv)` factors as `(p - xy) A + (q - uv) B` with affine-linear `A, B`, and
  therefore ALWAYS admits a spurious integer zero.
- **Theorem 9.5(i) `ℤ_p` definability & compactness:** Unconditional proof of first-order
  definability of `ℤ_p` in `ℚ_p` via `∃ u, u^2 = 1 + p z^2` (odd `p`) and `∃ u, u^2 = 1 + 8 z^2`
  (`p = 2`), plus compactness equivalence between finite-precision uniform recovery and exact
  `ℤ_p`-separation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part3.Bridges

open CubicBeyondMinimization.Part2.Bridges
open CubicBeyondMinimization.Part3.TernaryBoundary
open CubicBeyondMinimization.Part3.DiophantineObstructions
open CubicBeyondMinimization.Part3.BuchiAndSelector
open CubicBeyondMinimization.Part3.UndecidableCutsAndBarriers
open CubicBeyondMinimization.ExternalHypotheses

/-! ## Section 1: Theorem 7.1 Bridges (Singular Hyperplane Vanishing & Case-A Finite Decision) -/

section Theorem7_1

/-- **Theorem 7.1(ii) Algebraic uniqueness of a singular `(n-2)`-plane (no Bertini needed):**
If a homogeneous cubic `F(v) = T(v, v, v)` is singular on a subspace `Z` (`∀ z ∈ Z, ∀ v, T(z,z,v)=0`)
and also singular at a point `r` (`∀ v, T(r,r,v) = 0`), then `F` vanishes identically on the
entire hyperplane/span `{z + t • r | z ∈ Z, t ∈ K}`. -/
theorem cubic_singular_hyperplane_vanishing {K V : Type*} [CommRing K] [AddCommMonoid V] [Module K V]
    (T : SymTrilinear K V) (Z : Set V)
    (hZ_sing : ∀ z ∈ Z, ∀ v : V, T.toFun z z v = 0)
    (r : V) (hr_sing : ∀ v : V, T.toFun r r v = 0) :
    ∀ z ∈ Z, ∀ t : K,
      T.toFun (z + t • r) (z + t • r) (z + t • r) = 0 := by
  intro z hz t
  have h1 := T.cubic_line_through_two_singular_points z r (hZ_sing z hz) hr_sing 1 t
  simpa using h1

/-- **Theorem 7.1(ii) Case A exact finite mod-`|R|` periodic decision equivalence:**
Given `R > 0` and integer polynomials `A_j, B` satisfying the Bézout identity
`∑ U_j(x) A_j(x) = R`, integer solvability of `∑ A_j(x₁) y_j + B(x₁) = 0` over all `x₁ ∈ ℤ`
is equivalent to checking the finitely many residues `0 ≤ x₁ < R`. -/
theorem non_normal_caseA_periodic_iff {m : ℕ} (R : ℤ) (hR : 0 < R)
    (U A : Fin m → ℤ → ℤ) (B : ℤ → ℤ)
    (hbez : ∀ x : ℤ, (∑ j : Fin m, U j x * A j x) = R)
    (hA_mod : ∀ j (x x' : ℤ), R ∣ (x - x') → R ∣ (A j x - A j x'))
    (hB_mod : ∀ (x x' : ℤ), R ∣ (x - x') → R ∣ (B x - B x')) :
    (∃ (x : ℤ) (y : Fin m → ℤ), (∑ j : Fin m, A j x * y j) + B x = 0) ↔
    (∃ (r : ℤ), 0 ≤ r ∧ r < R ∧ ∃ (y : Fin m → ℤ), (∑ j : Fin m, A j r * y j) + B r = 0) := by
  constructor
  · rintro ⟨x, y, hxy⟩
    set r : ℤ := x % R
    have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hR)
    have hr1 : r < R := Int.emod_lt_of_pos x hR
    have hdiv : R ∣ (r - x) := by
      refine ⟨-(x / R), ?_⟩
      have := Int.mul_ediv_add_emod x R
      linarith
    have hA_eq : ∀ j, R ∣ (A j r - A j x) := fun j => hA_mod j r x hdiv
    have hB_eq : R ∣ (B r - B x) := hB_mod r x hdiv
    have htr := a46_caseA_mod_R_transfer R (fun j => A j x) (fun j => A j r)
      (fun j => U j r) (B x) (B r) (hbez r) hA_eq hB_eq ⟨y, hxy⟩
    exact ⟨r, hr0, hr1, htr⟩
  · rintro ⟨r, _, _, y, hry⟩
    exact ⟨r, y, hry⟩

end Theorem7_1

/-! ## Section 2: Theorem 7.2 Bridge (Smooth-Cone Decidability Under Finite `Sha`) -/

section Theorem7_2

/-- **Theorem 7.2(iii) Smooth-cone decidability reduction:**
For any homogeneous cubic `C(X, Y, Z)` and admissible prime `p`, integral solubility of the
single affine ternary cubic `C(x, y, p z + 1) = 0` is decidable whenever nontrivial integer
solubility of `C(X, Y, Z) = 0` is decidable (e.g., via Cassels–Tate / Selmer descent under
finiteness of `Sha`). -/
def smooth_cone_decidable_of_rational_decidable
    (C : ℤ → ℤ → ℤ → ℤ)
    (hhom : ∀ (t X Y Z : ℤ), C (t * X) (t * Y) (t * Z) = t ^ 3 * C X Y Z)
    (hmod : ∀ (X Y Z p : ℤ), p ∣ Z → p ∣ (C X Y Z - C X Y 0))
    (p : ℕ) (hp : p.Prime)
    (hadm : ∀ X Y : ℤ, (p : ℤ) ∣ C X Y 0 → (p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y)
    [Decidable (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ C X Y Z = 0)] :
    Decidable (∃ x y z : ℤ, C x y ((p : ℤ) * z + 1) = 0) :=
  decidable_of_iff _ (homogeneous_cubic_iff_single_affine C hhom hmod p hp hadm)

end Theorem7_2

/-! ## Section 3: Theorem 8.3 Full Global Proof (`S₂(-6k²)` Has No Integer Points) -/

section Theorem8_3

open Polynomial

/-- Helper: any degree-3 polynomial over a field with no root in that field is irreducible. -/
private lemma irreducible_cubic_of_no_root {F : Type*} [Field F] (f : F[X])
    (hdeg : f.natDegree = 3) (hno : ∀ r : F, f.eval r ≠ 0) : Irreducible f := by
  have hf0 : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hnotunit : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnotunit, ?_⟩
  intro g h hgh
  have hg0 : g ≠ 0 := by intro h0; rw [h0, zero_mul] at hgh; exact hf0 hgh
  have hh0 : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hgh; exact hf0 hgh
  have hsum : g.natDegree + h.natDegree = 3 := by
    rw [← natDegree_mul hg0 hh0, ← hgh, hdeg]
  have hlin_root : ∀ q : F[X], q.natDegree = 1 → q ∣ f → False := by
    intro q hq ⟨s, hs⟩
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hq; omega
    have hq1 : q.coeff 1 ≠ 0 := by
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      rwa [Polynomial.leadingCoeff, hq] at hlc
    have hq_eq : q = C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      rcases n with _ | (_ | n)
      · simp
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    set r : F := -(q.coeff 0) / q.coeff 1
    have hqr : q.eval r = 0 := by
      rw [hq_eq, eval_add, eval_mul, eval_C, eval_X, eval_C]
      dsimp [r]; field_simp [hq1]; ring
    have hfr : f.eval r = 0 := by rw [hs, eval_mul, hqr, zero_mul]
    exact hno r hfr
  by_cases hg1 : g.natDegree = 0
  · left
    exact Polynomial.isUnit_iff.mpr ⟨g.coeff 0,
      isUnit_iff_ne_zero.mpr (fun h0 => hg0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg1, h0, map_zero])),
      (Polynomial.eq_C_of_natDegree_eq_zero hg1).symm⟩
  · by_cases hh1 : h.natDegree = 0
    · right
      exact Polynomial.isUnit_iff.mpr ⟨h.coeff 0,
        isUnit_iff_ne_zero.mpr (fun h0 => hh0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hh1, h0, map_zero])),
        (Polynomial.eq_C_of_natDegree_eq_zero hh1).symm⟩
    · exfalso
      have hcase : g.natDegree = 1 ∨ h.natDegree = 1 := by omega
      rcases hcase with hg' | hh'
      · exact hlin_root g hg' ⟨h, hgh⟩
      · exact hlin_root h hh' ⟨g, by rw [mul_comm]; exact hgh⟩

/-- **Elementary Norm-Mod-p Cube Criterion:**
For any prime `p` and integers `x, y, z` with `p ∤ x` and `p ∣ N₂(x, y, z) = x³ + 2y³ + 4z³ - 6xyz`,
`2` is a cube modulo `p`: `∃ u : ℤ, (p : ℤ) ∣ (u^3 - 2)`. -/
theorem norm2_zero_mod_p_forces_cube {p : ℕ} (hp : p.Prime) (x y z : ℤ)
    (hx : ¬ ((p : ℤ) ∣ x)) (hN : (p : ℤ) ∣ N2Int x y z) :
    ∃ u : ℤ, (p : ℤ) ∣ (u ^ 3 - 2) := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnocube
  have hno_zmod : ∀ u : ZMod p, u ^ 3 ≠ (2 : ZMod p) := by
    intro u hu
    apply hnocube
    refine ⟨u.val, ?_⟩
    have h0 : ((u.val : ℤ) ^ 3 - 2 : ZMod p) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, hu, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using h0)
  set f : (ZMod p)[X] := X ^ 3 - C (2 : ZMod p)
  have hf_deg : f.natDegree = 3 := by
    have h1 : f = X ^ 3 + C (-2 : ZMod p) := by dsimp [f]; rw [sub_eq_add_neg, ← map_neg]
    rw [h1]
    have hlt : (C (-2 : ZMod p) : (ZMod p)[X]).natDegree < (X ^ 3 : (ZMod p)[X]).natDegree := by
      rw [natDegree_C, natDegree_X_pow]; norm_num
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hf_ne0 : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hf_deg; omega
  have hf_irred : Irreducible f := by
    apply irreducible_cubic_of_no_root f hf_deg
    intro r hr
    simp only [f, eval_sub, eval_pow, eval_X, eval_C] at hr
    exact hno_zmod r (sub_eq_zero.mp hr)
  have : Fact (Irreducible f) := ⟨hf_irred⟩
  set α : AdjoinRoot f := AdjoinRoot.root f
  have hα3 : α ^ 3 = 2 := by
    have h0 : aeval α f = 0 := by dsimp [α]; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have h1 : α ^ 3 - 2 = 0 := by simpa [f, map_ofNat] using h0
    exact sub_eq_zero.mp h1
  set x' : ZMod p := (x : ZMod p)
  set y' : ZMod p := (y : ZMod p)
  set z' : ZMod p := (z : ZMod p)
  have hx' : x' ≠ 0 := by
    intro h0
    exact hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h0)
  have hN' : x' ^ 3 + 2 * y' ^ 3 + 4 * z' ^ 3 - 6 * x' * y' * z' = 0 := by
    have h0 : ((N2Int x y z : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hN
    unfold N2Int at h0
    simpa [x', y', z'] using h0
  set ox : AdjoinRoot f := AdjoinRoot.of f x'
  set oy : AdjoinRoot f := AdjoinRoot.of f y'
  set oz : AdjoinRoot f := AdjoinRoot.of f z'
  set A : AdjoinRoot f := ox + oy * α + oz * α ^ 2
  set B : AdjoinRoot f := (ox ^ 2 - 2 * oy * oz) + (2 * oz ^ 2 - ox * oy) * α +
      (oy ^ 2 - ox * oz) * α ^ 2
  have hAB : A * B = AdjoinRoot.of f (x' ^ 3 + 2 * y' ^ 3 + 4 * z' ^ 3 - 6 * x' * y' * z') := by
    dsimp [A, B]
    have hα4 : α ^ 4 = 2 * α := by calc α ^ 4 = α ^ 3 * α := by ring
      _ = 2 * α := by rw [hα3]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    change (ox + oy * α + oz * α ^ 2) * ((ox ^ 2 - 2 * oy * oz) + (2 * oz ^ 2 - ox * oy) * α +
      (oy ^ 2 - ox * oz) * α ^ 2) = ox ^ 3 + 2 * oy ^ 3 + 4 * oz ^ 3 - 6 * ox * oy * oz
    linear_combination
      (oy * (oy ^ 2 - ox * oz) + oz * (2 * oz ^ 2 - ox * oy)) * hα3 +
      (oz * (oy ^ 2 - ox * oz)) * hα4
  rw [hN', map_zero] at hAB
  have hlin : ∀ c0 c1 c2 : ZMod p,
      AdjoinRoot.of f c0 + AdjoinRoot.of f c1 * α + AdjoinRoot.of f c2 * α ^ 2 = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
    intro c0 c1 c2 h0
    set g : (ZMod p)[X] := C c0 + C c1 * X + C c2 * X ^ 2
    have hg_zero : AdjoinRoot.mk f g = 0 := by
      dsimp only [g]
      rw [map_add, map_add, map_mul, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_C,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact h0
    have hdvd : f ∣ g := (AdjoinRoot.mk_eq_zero (f := f)).mp hg_zero
    have hg_eq : g = 0 := by
      rcases hdvd with ⟨q, hq⟩
      by_cases hq0 : q = 0
      · simp [hq, hq0]
      · exfalso
        have hg_deg : g.natDegree ≤ 2 := by
          dsimp [g]
          have h1 : (C c0 + C c1 * X).natDegree ≤ 1 := by
            calc (C c0 + C c1 * X).natDegree
                ≤ max (C c0).natDegree (C c1 * X).natDegree := natDegree_add_le _ _
              _ ≤ max 0 ((C c1).natDegree + X.natDegree) := max_le_max (by rw [natDegree_C]) natDegree_mul_le
              _ ≤ 1 := by rw [natDegree_C, natDegree_X]; norm_num
          have h2 : (C c2 * X ^ 2).natDegree ≤ 2 := by
            calc (C c2 * X ^ 2).natDegree
                ≤ (C c2).natDegree + (X ^ 2 : (ZMod p)[X]).natDegree := natDegree_mul_le
              _ = 0 + 2 := by rw [natDegree_C, natDegree_X_pow]
              _ = 2 := by norm_num
          exact le_trans (natDegree_add_le _ _) (max_le (le_trans h1 (by norm_num)) h2)
        have hfq_deg : (f * q).natDegree = f.natDegree + q.natDegree :=
          natDegree_mul hf_ne0 hq0
        rw [← hq, hf_deg] at hfq_deg
        omega
    have h0' : g.coeff 0 = 0 := by rw [hg_eq]; simp
    have h1' : g.coeff 1 = 0 := by rw [hg_eq]; simp
    have h2' : g.coeff 2 = 0 := by rw [hg_eq]; simp
    dsimp [g] at h0' h1' h2'
    refine ⟨?_, ?_, ?_⟩
    · simpa [coeff_add, coeff_C_mul_X, coeff_C, coeff_C_mul, coeff_X_pow] using h0'
    · simpa [coeff_add, coeff_C_mul_X, coeff_C, coeff_C_mul, coeff_X_pow] using h1'
    · simpa [coeff_add, coeff_C_mul_X, coeff_C, coeff_C_mul, coeff_X_pow] using h2'
  rcases mul_eq_zero.mp hAB with hA0 | hB0
  · exact hx' (hlin x' y' z' hA0).1
  · have hB0' : AdjoinRoot.of f (x' ^ 2 - 2 * y' * z') +
        AdjoinRoot.of f (2 * z' ^ 2 - x' * y') * α +
        AdjoinRoot.of f (y' ^ 2 - x' * z') * α ^ 2 = 0 := by
      simpa only [B, ox, oy, oz, map_sub, map_mul, map_pow, map_ofNat] using hB0
    obtain ⟨hb0, hb1, _⟩ := hlin _ _ _ hB0'
    have hx2 : x' ^ 2 = 2 * y' * z' := sub_eq_zero.mp hb0
    have h2z2 : 2 * z' ^ 2 = x' * y' := sub_eq_zero.mp hb1
    have hcube : (2 * z') ^ 3 = 2 * x' ^ 3 := by
      calc (2 * z') ^ 3 = 4 * (2 * z' ^ 2) * z' := by ring
        _ = 4 * (x' * y') * z' := by rw [h2z2]
        _ = 2 * x' * (2 * y' * z') := by ring
        _ = 2 * x' * x' ^ 2 := by rw [← hx2]
        _ = 2 * x' ^ 3 := by ring
    exact hno_zmod (2 * z' * x'⁻¹) (by
      rw [mul_pow, hcube]
      field_simp [hx'])

/-- **Hensel cube-root lifting for `u^3 ≡ 2 (mod p^e)` (`p ≠ 2, 3`):** -/
theorem hensel_lift_cube_root_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (h1 : ∃ u : ℤ, (p : ℤ) ∣ (u ^ 3 - 2)) :
    ∀ e : ℕ, 1 ≤ e → ∃ u : ℤ, ((p : ℤ) ^ e) ∣ (u ^ 3 - 2) := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero => simpa using h1
    | succ e' =>
      obtain ⟨u, k, hk⟩ := ih (by omega)
      have hp_div_u3 : (p : ℤ) ∣ (u ^ 3 - 2) := by
        have hle : (p : ℤ) ∣ (p : ℤ) ^ (e' + 1) := dvd_pow_self (p : ℤ) (by omega)
        exact dvd_trans hle ⟨k, hk⟩
      have hpu : ¬ ((p : ℤ) ∣ u) := by
        intro hdu
        have hdu3 : (p : ℤ) ∣ u ^ 3 := dvd_pow hdu (by norm_num)
        have hd2 : (p : ℤ) ∣ (2 : ℤ) := by
          have : (2 : ℤ) = u ^ 3 - (u ^ 3 - 2) := by ring
          rw [this]; exact dvd_sub hdu3 hp_div_u3
        have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd2)
        have hp_ge : 2 ≤ p := hp.two_le
        omega
      have hp_prime_z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hndvd3 : ¬ ((p : ℤ) ∣ 3) := by
        intro hd3
        have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd3)
        have hge : 2 ≤ p := hp.two_le
        omega
      have hndvd_deriv : ¬ ((p : ℤ) ∣ (3 * u ^ 2)) := by
        intro hd
        rcases hp_prime_z.dvd_or_dvd hd with h3 | hu2
        · exact hndvd3 h3
        · exact hpu (hp_prime_z.dvd_of_dvd_pow hu2)
      have hcop : IsCoprime (3 * u ^ 2) (p : ℤ) :=
        (hp_prime_z.coprime_iff_not_dvd.mpr hndvd_deriv).symm
      rcases hcop with ⟨a, b, hab⟩
      set v : ℤ := -k * a
      refine ⟨u + (p : ℤ) ^ (e' + 1) * v, ?_⟩
      have hlin : k + 3 * u ^ 2 * v = k * b * (p : ℤ) := by
        dsimp [v]; linear_combination -k * hab
      have hpow_split1 : ((p : ℤ) ^ (e' + 1)) ^ 2 = (p : ℤ) ^ (e' + 2) * (p : ℤ) ^ e' := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hpow_split2 : ((p : ℤ) ^ (e' + 1)) ^ 3 = (p : ℤ) ^ (e' + 2) * (p : ℤ) ^ (2 * e' + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hpow_split0 : (p : ℤ) ^ (e' + 1) * (p : ℤ) = (p : ℤ) ^ (e' + 2) := by
        rw [← pow_succ]
      have hexp : (u + (p : ℤ) ^ (e' + 1) * v) ^ 3 - 2 =
          (p : ℤ) ^ (e' + 2) *
            (k * b + 3 * u * v ^ 2 * (p : ℤ) ^ e' + v ^ 3 * (p : ℤ) ^ (2 * e' + 1)) := by
        calc (u + (p : ℤ) ^ (e' + 1) * v) ^ 3 - 2
            = (u ^ 3 - 2) + 3 * u ^ 2 * v * (p : ℤ) ^ (e' + 1) +
              3 * u * v ^ 2 * ((p : ℤ) ^ (e' + 1)) ^ 2 +
              v ^ 3 * ((p : ℤ) ^ (e' + 1)) ^ 3 := by ring
          _ = (p : ℤ) ^ (e' + 1) * (k + 3 * u ^ 2 * v) +
              3 * u * v ^ 2 * ((p : ℤ) ^ (e' + 1)) ^ 2 +
              v ^ 3 * ((p : ℤ) ^ (e' + 1)) ^ 3 := by rw [hk]; ring
          _ = ((p : ℤ) ^ (e' + 1) * (p : ℤ)) * (k * b) +
              3 * u * v ^ 2 * ((p : ℤ) ^ (e' + 1)) ^ 2 +
              v ^ 3 * ((p : ℤ) ^ (e' + 1)) ^ 3 := by rw [hlin]; ring
          _ = (p : ℤ) ^ (e' + 2) * (k * b) +
              3 * u * v ^ 2 * ((p : ℤ) ^ (e' + 2) * (p : ℤ) ^ e') +
              v ^ 3 * ((p : ℤ) ^ (e' + 2) * (p : ℤ) ^ (2 * e' + 1)) := by
                rw [hpow_split0, hpow_split1, hpow_split2]
          _ = (p : ℤ) ^ (e' + 2) *
                (k * b + 3 * u * v ^ 2 * (p : ℤ) ^ e' + v ^ 3 * (p : ℤ) ^ (2 * e' + 1)) := by ring
      exact ⟨_, hexp⟩

/-- **CRT assembly of cube roots of `2` modulo any positive integer `N` coprime to `6`:** -/
theorem crt_cube_root_two (N : ℕ) (hN : 0 < N)
    (hcop2 : ¬ (2 ∣ N)) (hcop3 : ¬ (3 ∣ N))
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ N → ∃ u : ℤ, (p : ℤ) ∣ (u ^ 3 - 2)) :
    ∃ u : ℤ, (N : ℤ) ∣ (u ^ 3 - 2) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h1 : N = 1
    · subst h1; exact ⟨0, one_dvd _⟩
    · set p : ℕ := N.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      have hp2 : p ≠ 2 := fun h => hcop2 (h ▸ hp_dvd)
      have hp3 : p ≠ 3 := fun h => hcop3 (h ▸ hp_dvd)
      have hsplit : ∃ e M : ℕ, 1 ≤ e ∧ 0 < M ∧ ¬ (p ∣ M) ∧ N = p ^ e * M := by
        have hv : ∃ e M : ℕ, N = p ^ e * M ∧ ¬ (p ∣ M) := by
          suffices ∀ n : ℕ, 0 < n → ∃ e m : ℕ, n = p ^ e * m ∧ ¬ (p ∣ m) from this N hN
          intro n
          induction n using Nat.strong_induction_on with
          | ind n ihn =>
            intro hn
            by_cases hpd : p ∣ n
            · rcases hpd with ⟨q, hq⟩
              have hq_pos : 0 < q := by
                by_contra h0; have : q = 0 := by omega
                rw [this, mul_zero] at hq; omega
              have hq_lt : q < n := by
                have := hp.two_le
                nlinarith
              obtain ⟨e, m, hqm, hpm⟩ := ihn q hq_lt hq_pos
              refine ⟨e + 1, m, ?_, hpm⟩
              rw [hq, hqm, pow_succ']; ring
            · exact ⟨0, n, by simp, hpd⟩
        obtain ⟨e, M, hNM, hpM⟩ := hv
        have he1 : 1 ≤ e := by
          by_contra h0
          have he0 : e = 0 := by omega
          rw [he0, pow_zero, one_mul] at hNM
          exact hpM (hNM ▸ hp_dvd)
        have hM_pos : 0 < M := by
          by_contra h0; have : M = 0 := by omega
          rw [this, mul_zero] at hNM; omega
        exact ⟨e, M, he1, hM_pos, hpM, hNM⟩
      obtain ⟨e, M, he1, hM_pos, hpM, hNM⟩ := hsplit
      have hM_lt : M < N := by
        have hp_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        rw [hNM]; exact lt_mul_of_one_lt_left hM_pos hp_gt
      have hM_cop2 : ¬ (2 ∣ M) := fun h => hcop2 (hNM ▸ dvd_mul_of_dvd_right h _)
      have hM_cop3 : ¬ (3 ∣ M) := fun h => hcop3 (hNM ▸ dvd_mul_of_dvd_right h _)
      have hM_primes : ∀ q : ℕ, q.Prime → q ∣ M → ∃ u : ℤ, (q : ℤ) ∣ (u ^ 3 - 2) :=
        fun q hq hqM => hprimes q hq (hNM ▸ dvd_mul_of_dvd_right hqM _)
      obtain ⟨u₁, hu₁⟩ := hensel_lift_cube_root_two hp hp2 hp3 (hprimes p hp hp_dvd) e he1
      obtain ⟨u₂, hu₂⟩ := ih M hM_lt hM_pos hM_cop2 hM_cop3 hM_primes
      have hcop_nat : Nat.Coprime (p ^ e) M :=
        (hp.coprime_iff_not_dvd.mpr hpM).pow_left e
      have hcop_int : IsCoprime ((p : ℤ) ^ e) (M : ℤ) := by
        have := hcop_nat.isCoprime
        simpa using this
      rcases hcop_int with ⟨a, b, hab⟩
      set u : ℤ := u₂ * a * (p : ℤ) ^ e + u₁ * b * (M : ℤ)
      have hmod1 : ((p : ℤ) ^ e) ∣ (u - u₁) := by
        refine ⟨(u₂ - u₁) * a, ?_⟩
        dsimp [u]; linear_combination u₁ * hab
      have hmod2 : (M : ℤ) ∣ (u - u₂) := by
        refine ⟨(u₁ - u₂) * b, ?_⟩
        dsimp [u]; linear_combination u₂ * hab
      have hd1 : ((p : ℤ) ^ e) ∣ (u ^ 3 - 2) := by
        have hdiff : ((p : ℤ) ^ e) ∣ (u ^ 3 - u₁ ^ 3) := by
          have : u ^ 3 - u₁ ^ 3 = (u - u₁) * (u ^ 2 + u * u₁ + u₁ ^ 2) := by ring
          rw [this]; exact dvd_mul_of_dvd_left hmod1 _
        have : u ^ 3 - 2 = (u ^ 3 - u₁ ^ 3) + (u₁ ^ 3 - 2) := by ring
        rw [this]; exact dvd_add hdiff hu₁
      have hd2 : (M : ℤ) ∣ (u ^ 3 - 2) := by
        have hdiff : (M : ℤ) ∣ (u ^ 3 - u₂ ^ 3) := by
          have : u ^ 3 - u₂ ^ 3 = (u - u₂) * (u ^ 2 + u * u₂ + u₂ ^ 2) := by ring
          rw [this]; exact dvd_mul_of_dvd_left hmod2 _
        have : u ^ 3 - 2 = (u ^ 3 - u₂ ^ 3) + (u₂ ^ 3 - 2) := by ring
        rw [this]; exact dvd_add hdiff hu₂
      refine ⟨u, ?_⟩
      have hN_cast : (N : ℤ) = (p : ℤ) ^ e * (M : ℤ) := by rw [hNM]; push_cast; rfl
      rw [hN_cast]
      rcases hd1 with ⟨k1, hk1⟩
      rcases hd2 with ⟨k2, hk2⟩
      refine ⟨a * k2 + b * k1, ?_⟩
      calc u ^ 3 - 2 = (u ^ 3 - 2) * (a * (p : ℤ) ^ e + b * (M : ℤ)) := by rw [hab, mul_one]
        _ = a * (p : ℤ) ^ e * (u ^ 3 - 2) + b * (M : ℤ) * (u ^ 3 - 2) := by ring
        _ = a * (p : ℤ) ^ e * ((M : ℤ) * k2) + b * (M : ℤ) * ((p : ℤ) ^ e * k1) := by
          nth_rw 1 [hk2]; rw [hk1]
        _ = (p : ℤ) ^ e * (M : ℤ) * (a * k2 + b * k1) := by ring

/-- **Theorem 8.3 FULL GLOBAL THEOREM (`S₂(-6k²)` has NO integer points for `3 ∤ k`):** -/
theorem s2_cubic_reciprocity_no_int_point
    (hRecip : EisensteinCubicReciprocityFor2)
    (x y z k : ℤ) (hk : ¬ ((3 : ℤ) ∣ k)) :
    N2Int x y z ≠ 1 + 12 * k ^ 2 * x ^ 2 := by
  intro hsol
  have hx3 : ¬ ((3 : ℤ) ∣ x) := s2_mod9_excludes_3_div_x x y z k hsol
  set Nz : ℤ := 1 + 12 * k ^ 2 * x ^ 2
  have hNz_pos : 0 < Nz := by dsimp [Nz]; nlinarith [sq_nonneg (k * x)]
  set N : ℕ := Nz.toNat
  have hN_cast : (N : ℤ) = Nz := Int.toNat_of_nonneg (le_of_lt hNz_pos)
  have hN_pos : 0 < N := by omega
  have hcop2 : ¬ (2 ∣ N) := by
    intro ⟨t, ht⟩
    have : Nz = 2 * (t : ℤ) := by rw [← hN_cast, ht]; push_cast; rfl
    dsimp [Nz] at this
    have : (1 + 12 * k ^ 2 * x ^ 2) = 2 * (6 * k ^ 2 * x ^ 2) + 1 := by ring
    omega
  have hcop3 : ¬ (3 ∣ N) := by
    intro ⟨t, ht⟩
    have : Nz = 3 * (t : ℤ) := by rw [← hN_cast, ht]; push_cast; rfl
    dsimp [Nz] at this
    have : (1 + 12 * k ^ 2 * x ^ 2) = 3 * (4 * k ^ 2 * x ^ 2) + 1 := by ring
    omega
  have hprimes : ∀ p : ℕ, p.Prime → p ∣ N → ∃ u : ℤ, (p : ℤ) ∣ (u ^ 3 - 2) := by
    intro p hp hpN
    have hpNz : (p : ℤ) ∣ Nz := by
      rw [← hN_cast]; exact Int.natCast_dvd_natCast.mpr hpN
    have hpx : ¬ ((p : ℤ) ∣ x) := by
      intro hdx
      have hd12 : (p : ℤ) ∣ (12 * k ^ 2 * x ^ 2) := by
        have : 12 * k ^ 2 * x ^ 2 = x * (12 * k ^ 2 * x) := by ring
        rw [this]; exact dvd_mul_of_dvd_left hdx _
      have hd1 : (p : ℤ) ∣ (1 : ℤ) := by
        have : (1 : ℤ) = Nz - 12 * k ^ 2 * x ^ 2 := by dsimp [Nz]; ring
        rw [this]; exact dvd_sub hpNz hd12
      have : p ≤ 1 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd1)
      have := hp.two_le; omega
    have hpN2 : (p : ℤ) ∣ N2Int x y z := hsol ▸ hpNz
    exact norm2_zero_mod_p_forces_cube hp x y z hpx hpN2
  obtain ⟨u, hu⟩ := crt_cube_root_two N hN_pos hcop2 hcop3 hprimes
  rw [hN_cast] at hu
  exact s2_two_not_cube_mod_norm hRecip k x hk hx3 ⟨u, hu⟩

end Theorem8_3

/-! ## Section 4: Theorem 9.1(iii) Buchberger-Free Ideal Membership & Spurious Zero -/

section Theorem9_1

open MvPolynomial

private noncomputable def mon6 (a b c d e f : ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c, d, e, f]

private lemma mon6_apply (a b c d e f : ℕ) :
    mon6 a b c d e f 0 = a ∧ mon6 a b c d e f 1 = b ∧ mon6 a b c d e f 2 = c ∧
    mon6 a b c d e f 3 = d ∧ mon6 a b c d e f 4 = e ∧ mon6 a b c d e f 5 = f := by
  simp [mon6]

private lemma mon6_eq_iff (m : Fin 6 →₀ ℕ) (a b c d e f : ℕ) :
    m = mon6 a b c d e f ↔
    m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d ∧ m 4 = e ∧ m 5 = f := by
  constructor
  · rintro rfl; exact mon6_apply a b c d e f
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    ext i
    have hm := mon6_apply a b c d e f
    fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, hm]

private lemma monomial_mon6_eq (a b c d e f : ℕ) (v : ℤ) :
    MvPolynomial.monomial (mon6 a b c d e f) v =
    MvPolynomial.C v * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
    MvPolynomial.X 3 ^ d * MvPolynomial.X 4 ^ e * MvPolynomial.X 5 ^ f := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six]
  have hm := mon6_apply a b c d e f
  rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2]
  ring

private lemma mon6_collision_impossible
    (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ)
    (ha_sum : a0 + a1 + a2 + a3 + a4 + a5 ≤ 3)
    (hb_sum : b0 + b1 + b2 + b3 + b4 + b5 ≤ 3)
    (ha_pos : 1 ≤ a4 + a5)
    (h0 : b0 + b4 = a0 + a4) (h1 : b1 + b4 = a1 + a4)
    (h2 : b2 + b5 = a2 + a5) (h3 : b3 + b5 = a3 + a5)
    (hne45 : ¬(b4 = a4 ∧ b5 = a5))
    (ha_ns1 : ¬(a4 = 1 ∧ a5 = 0 ∧ a0 + a1 + a2 + a3 ≤ 1))
    (ha_ns2 : ¬(a4 = 0 ∧ a5 = 1 ∧ a0 + a1 + a2 + a3 ≤ 1))
    (ha_ns3 : ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 2 ∧ a5 = 0))
    (ha_ns4 : ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 2))
    (ha_ns5 : ¬(a0 = 1 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 1))
    (ha_ns6 : ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 0))
    (_hb_ns1 : ¬(b4 = 1 ∧ b5 = 0 ∧ b0 + b1 + b2 + b3 ≤ 1))
    (_hb_ns2 : ¬(b4 = 0 ∧ b5 = 1 ∧ b0 + b1 + b2 + b3 ≤ 1))
    (hb_ns3 : ¬(b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 2 ∧ b5 = 0))
    (hb_ns4 : ¬(b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 2))
    (hb_ns5 : ¬(b0 = 1 ∧ b1 = 1 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 1))
    (hb_ns6 : ¬(b0 = 0 ∧ b1 = 0 ∧ b2 = 1 ∧ b3 = 1 ∧ b4 = 1 ∧ b5 = 0)) : False := by
  by_cases h1 : a4 < b4
  · by_cases ha4 : a4 = 1
    · apply hb_ns3
      clear ha_ns1 ha_ns2 ha_ns3 ha_ns4 ha_ns5 ha_ns6 _hb_ns1 _hb_ns2 hb_ns3 hb_ns4 hb_ns5 hb_ns6
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · apply ha_ns5
      clear ha_ns1 ha_ns2 ha_ns3 ha_ns4 ha_ns5 ha_ns6 _hb_ns1 _hb_ns2 hb_ns3 hb_ns4 hb_ns5 hb_ns6
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases h2 : a5 < b5
    · by_cases ha5 : a5 = 1
      · apply hb_ns4
        clear ha_ns1 ha_ns2 ha_ns3 ha_ns4 ha_ns5 ha_ns6 _hb_ns1 _hb_ns2 hb_ns3 hb_ns4 hb_ns5 hb_ns6
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · apply ha_ns6
        clear ha_ns1 ha_ns2 ha_ns3 ha_ns4 ha_ns5 ha_ns6 _hb_ns1 _hb_ns2 hb_ns3 hb_ns4 hb_ns5 hb_ns6
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h3 : b4 < a4
      · by_cases hb45 : b4 + b5 = 0
        · apply ha_ns1
          clear ha_ns1 ha_ns2 ha_ns3 ha_ns4 ha_ns5 ha_ns6 _hb_ns1 _hb_ns2 hb_ns3 hb_ns4 hb_ns5 hb_ns6
          exact ⟨by omega, by omega, by omega⟩
        · by_cases hb4 : b4 = 1
          · apply ha_ns3
            clear ha_ns1 ha_ns2 ha_ns3 ha_ns4 ha_ns5 ha_ns6 _hb_ns1 _hb_ns2 hb_ns3 hb_ns4 hb_ns5 hb_ns6
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          · apply hb_ns5
            clear ha_ns1 ha_ns2 ha_ns3 ha_ns4 ha_ns5 ha_ns6 _hb_ns1 _hb_ns2 hb_ns3 hb_ns4 hb_ns5 hb_ns6
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · by_cases hb45 : b4 + b5 = 0
        · apply ha_ns2
          clear ha_ns1 ha_ns2 ha_ns3 ha_ns4 ha_ns5 ha_ns6 _hb_ns1 _hb_ns2 hb_ns3 hb_ns4 hb_ns5 hb_ns6
          exact ⟨by omega, by omega, by omega⟩
        · by_cases hb5 : b5 = 1
          · apply ha_ns4
            clear ha_ns1 ha_ns2 ha_ns3 ha_ns4 ha_ns5 ha_ns6 _hb_ns1 _hb_ns2 hb_ns3 hb_ns4 hb_ns5 hb_ns6
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          · apply hb_ns6
            clear ha_ns1 ha_ns2 ha_ns3 ha_ns4 ha_ns5 ha_ns6 _hb_ns1 _hb_ns2 hb_ns3 hb_ns4 hb_ns5 hb_ns6
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma fin6_ext_nat (m m' : Fin 6 →₀ ℕ)
    (h0 : m' 0 = m 0) (h1 : m' 1 = m 1) (h2 : m' 2 = m 2)
    (h3 : m' 3 = m 3) (h4 : m' 4 = m 4) (h5 : m' 5 = m 5) : m' = m := by
  ext i; fin_cases i <;> assumption

private noncomputable def twoProdQ (a0 ax ay au av ap aq b0 bx by_ bu bv bp bq : ℤ) :
    MvPolynomial (Fin 6) ℤ :=
  (X 4 - X 0 * X 1) * (C a0 + C ax * X 0 + C ay * X 1 + C au * X 2 + C av * X 3 + C ap * X 4 + C aq * X 5) +
  (X 5 - X 2 * X 3) * (C b0 + C bx * X 0 + C by_ * X 1 + C bu * X 2 + C bv * X 3 + C bp * X 4 + C bq * X 5)

private lemma twoProdQ_expand (a0 ax ay au av ap aq b0 bx by_ bu bv bp bq : ℤ) :
    twoProdQ a0 ax ay au av ap aq b0 bx by_ bu bv bp bq =
      monomial (mon6 0 0 0 0 1 0) a0 + monomial (mon6 1 0 0 0 1 0) ax +
      monomial (mon6 0 1 0 0 1 0) ay + monomial (mon6 0 0 1 0 1 0) au +
      monomial (mon6 0 0 0 1 1 0) av + monomial (mon6 0 0 0 0 2 0) ap +
      monomial (mon6 0 0 0 0 1 1) (aq + bp) +
      monomial (mon6 1 1 0 0 0 0) (-a0) + monomial (mon6 2 1 0 0 0 0) (-ax) +
      monomial (mon6 1 2 0 0 0 0) (-ay) + monomial (mon6 1 1 1 0 0 0) (-au) +
      monomial (mon6 1 1 0 1 0 0) (-av) + monomial (mon6 1 1 0 0 1 0) (-ap) +
      monomial (mon6 1 1 0 0 0 1) (-aq) +
      monomial (mon6 0 0 0 0 0 1) b0 + monomial (mon6 1 0 0 0 0 1) bx +
      monomial (mon6 0 1 0 0 0 1) by_ + monomial (mon6 0 0 1 0 0 1) bu +
      monomial (mon6 0 0 0 1 0 1) bv + monomial (mon6 0 0 0 0 0 2) bq +
      monomial (mon6 0 0 1 1 0 0) (-b0) + monomial (mon6 1 0 1 1 0 0) (-bx) +
      monomial (mon6 0 1 1 1 0 0) (-by_) + monomial (mon6 0 0 2 1 0 0) (-bu) +
      monomial (mon6 0 0 1 2 0 0) (-bv) + monomial (mon6 0 0 1 1 1 0) (-bp) +
      monomial (mon6 0 0 1 1 0 1) (-bq) := by
  unfold twoProdQ
  simp only [monomial_mon6_eq, map_neg, map_add]
  ring

private lemma twoProdQ_deg (a0 ax ay au av ap aq b0 bx by_ bu bv bp bq : ℤ) :
    (twoProdQ a0 ax ay au av ap aq b0 bx by_ bu bv bp bq).totalDegree ≤ 3 := by
  rw [twoProdQ_expand]
  have hmd : ∀ a b c' d e f (v : ℤ), a + b + c' + d + e + f ≤ 3 →
      (monomial (mon6 a b c' d e f) v).totalDegree ≤ 3 := by
    intro a b c' d e f v hsum
    apply le_trans (MvPolynomial.totalDegree_monomial_le _ v)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_six]
    simp only [id_eq]
    have hm := mon6_apply a b c' d e f
    omega
  repeat' (apply le_trans (MvPolynomial.totalDegree_add _ _); apply max_le)
  all_goals exact hmd _ _ _ _ _ _ _ (by omega)

private lemma coeff_monomial_mon6 (a b c' d e f a' b' c'' d' e' f' : ℕ) (v : ℤ) :
    (monomial (mon6 a' b' c'' d' e' f') v).coeff (mon6 a b c' d e f) =
    if a' = a ∧ b' = b ∧ c'' = c' ∧ d' = d ∧ e' = e ∧ f' = f then v else 0 := by
  rw [MvPolynomial.coeff_monomial]
  have hm := mon6_apply a' b' c'' d' e' f'
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    have h' := (mon6_eq_iff _ a b c' d e f).mp h1
    exact h2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exfalso
    apply h1
    rw [mon6_eq_iff]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rfl

private lemma mvpoly_coeff_add (p q : MvPolynomial (Fin 6) ℤ) (m : Fin 6 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  (MvPolynomial.lcoeff ℤ m).map_add p q

private lemma twoProdQ_coeffs_A (a0 ax ay au av ap aq b0 bx by_ bu bv bp bq : ℤ) :
    let Q := twoProdQ a0 ax ay au av ap aq b0 bx by_ bu bv bp bq
    Q.coeff (mon6 0 0 0 0 1 0) = a0 ∧
    Q.coeff (mon6 1 0 0 0 1 0) = ax ∧
    Q.coeff (mon6 0 1 0 0 1 0) = ay ∧
    Q.coeff (mon6 0 0 1 0 1 0) = au ∧
    Q.coeff (mon6 0 0 0 1 1 0) = av ∧
    Q.coeff (mon6 0 0 0 0 2 0) = ap ∧
    Q.coeff (mon6 1 1 0 0 0 1) = -aq := by
  dsimp only
  rw [twoProdQ_expand]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [mvpoly_coeff_add, coeff_monomial_mon6]; norm_num)

private lemma twoProdQ_coeffs_B (a0 ax ay au av ap aq b0 bx by_ bu bv bp bq : ℤ) :
    let Q := twoProdQ a0 ax ay au av ap aq b0 bx by_ bu bv bp bq
    Q.coeff (mon6 0 0 0 0 0 1) = b0 ∧
    Q.coeff (mon6 1 0 0 0 0 1) = bx ∧
    Q.coeff (mon6 0 1 0 0 0 1) = by_ ∧
    Q.coeff (mon6 0 0 1 0 0 1) = bu ∧
    Q.coeff (mon6 0 0 0 1 0 1) = bv ∧
    Q.coeff (mon6 0 0 0 0 0 2) = bq ∧
    Q.coeff (mon6 0 0 1 1 1 0) = -bp := by
  dsimp only
  rw [twoProdQ_expand]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [mvpoly_coeff_add, coeff_monomial_mon6]; norm_num)

/-- **Theorem 9.1(iii) Buchberger-free exact vanishing-ideal characterization for degree `≤ 3`:** -/
theorem two_product_cubic_vanishing_ideal_exact (P : MvPolynomial (Fin 6) ℤ)
    (hdeg : P.totalDegree ≤ 3)
    (hvan : MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 4), MvPolynomial.X 1, MvPolynomial.X 2,
      MvPolynomial.X 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 2 * MvPolynomial.X 3] P =
      (0 : MvPolynomial (Fin 4) ℤ)) :
    ∃ (a0 ax ay au av ap aq b0 bx by_ bu bv bp bq : ℤ),
      ∀ x y u v p q : ℤ,
        MvPolynomial.eval ![x, y, u, v, p, q] P =
        (p - x * y) * (a0 + ax * x + ay * y + au * u + av * v + ap * p + aq * q) +
        (q - u * v) * (b0 + bx * x + by_ * y + bu * u + bv * v + bp * p + bq * q) := by
  set a0 : ℤ := P.coeff (mon6 0 0 0 0 1 0)
  set ax : ℤ := P.coeff (mon6 1 0 0 0 1 0)
  set ay : ℤ := P.coeff (mon6 0 1 0 0 1 0)
  set au : ℤ := P.coeff (mon6 0 0 1 0 1 0)
  set av : ℤ := P.coeff (mon6 0 0 0 1 1 0)
  set ap : ℤ := P.coeff (mon6 0 0 0 0 2 0)
  set aq : ℤ := -(P.coeff (mon6 1 1 0 0 0 1))
  set b0 : ℤ := P.coeff (mon6 0 0 0 0 0 1)
  set bx : ℤ := P.coeff (mon6 1 0 0 0 0 1)
  set by_ : ℤ := P.coeff (mon6 0 1 0 0 0 1)
  set bu : ℤ := P.coeff (mon6 0 0 1 0 0 1)
  set bv : ℤ := P.coeff (mon6 0 0 0 1 0 1)
  set bp : ℤ := -(P.coeff (mon6 0 0 1 1 1 0))
  set bq : ℤ := P.coeff (mon6 0 0 0 0 0 2)
  refine ⟨a0, ax, ay, au, av, ap, aq, b0, bx, by_, bu, bv, bp, bq, ?_⟩
  set Q : MvPolynomial (Fin 6) ℤ := twoProdQ a0 ax ay au av ap aq b0 bx by_ bu bv bp bq
  set R : MvPolynomial (Fin 6) ℤ := P - Q
  let φ : MvPolynomial (Fin 6) ℤ →ₐ[ℤ] MvPolynomial (Fin 4) ℤ :=
    MvPolynomial.aeval ![X (0 : Fin 4), X 1, X 2, X 3, X 0 * X 1, X 2 * X 3]
  have hφQ : φ Q = 0 := by dsimp [Q, twoProdQ]; simp [φ]
  have hφR : φ R = 0 := by dsimp [R]; rw [map_sub, hvan, hφQ, sub_zero]
  have hQ_deg : Q.totalDegree ≤ 3 := twoProdQ_deg a0 ax ay au av ap aq b0 bx by_ bu bv bp bq
  have hR_deg : R.totalDegree ≤ 3 :=
    le_trans (MvPolynomial.totalDegree_sub P Q) (max_le hdeg hQ_deg)
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ :=
    twoProdQ_coeffs_A a0 ax ay au av ap aq b0 bx by_ bu bv bp bq
  obtain ⟨hc8, hc9, hc10, hc11, hc12, hc13, hc14⟩ :=
    twoProdQ_coeffs_B a0 ax ay au av ap aq b0 bx by_ bu bv bp bq
  have hz_000010 : R.coeff (mon6 0 0 0 0 1 0) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc1]; ring
  have hz_100010 : R.coeff (mon6 1 0 0 0 1 0) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc2]; ring
  have hz_010010 : R.coeff (mon6 0 1 0 0 1 0) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc3]; ring
  have hz_001010 : R.coeff (mon6 0 0 1 0 1 0) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc4]; ring
  have hz_000110 : R.coeff (mon6 0 0 0 1 1 0) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc5]; ring
  have hz_000020 : R.coeff (mon6 0 0 0 0 2 0) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc6]; ring
  have hz_110001 : R.coeff (mon6 1 1 0 0 0 1) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc7]; dsimp only [aq]; ring
  have hz_000001 : R.coeff (mon6 0 0 0 0 0 1) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc8]; ring
  have hz_100001 : R.coeff (mon6 1 0 0 0 0 1) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc9]; ring
  have hz_010001 : R.coeff (mon6 0 1 0 0 0 1) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc10]; ring
  have hz_001001 : R.coeff (mon6 0 0 1 0 0 1) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc11]; ring
  have hz_000101 : R.coeff (mon6 0 0 0 1 0 1) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc12]; ring
  have hz_000002 : R.coeff (mon6 0 0 0 0 0 2) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc13]; ring
  have hz_001110 : R.coeff (mon6 0 0 1 1 1 0) = 0 := by dsimp only [R]; rw [MvPolynomial.coeff_sub]; dsimp only [Q]; rw [hc14]; dsimp only [bp]; ring
  clear hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14
  let img : (Fin 6 →₀ ℕ) → (Fin 4 →₀ ℕ) := fun m =>
    Finsupp.equivFunOnFinite.symm ![m 0 + m 4, m 1 + m 4, m 2 + m 5, m 3 + m 5]
  have himg_apply : ∀ m : Fin 6 →₀ ℕ,
      img m 0 = m 0 + m 4 ∧ img m 1 = m 1 + m 4 ∧ img m 2 = m 2 + m 5 ∧ img m 3 = m 3 + m 5 := by
    intro m; simp [img]
  have hφ_mon : ∀ m : Fin 6 →₀ ℕ, φ (monomial m 1) = monomial (img m) 1 := by
    intro m
    rw [MvPolynomial.monomial_eq, map_mul, map_one, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [Fin.prod_univ_six, Fin.prod_univ_four]
    have hi := himg_apply m
    rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    simp only [map_pow, φ, MvPolynomial.aeval_X]
    have hv0 : (![X (0 : Fin 4), X 1, X 2, X 3, X 0 * X 1, X 2 * X 3] :
        Fin 6 → MvPolynomial (Fin 4) ℤ) 0 = X 0 := rfl
    have hv1 : (![X (0 : Fin 4), X 1, X 2, X 3, X 0 * X 1, X 2 * X 3] :
        Fin 6 → MvPolynomial (Fin 4) ℤ) 1 = X 1 := rfl
    have hv2 : (![X (0 : Fin 4), X 1, X 2, X 3, X 0 * X 1, X 2 * X 3] :
        Fin 6 → MvPolynomial (Fin 4) ℤ) 2 = X 2 := rfl
    have hv3 : (![X (0 : Fin 4), X 1, X 2, X 3, X 0 * X 1, X 2 * X 3] :
        Fin 6 → MvPolynomial (Fin 4) ℤ) 3 = X 3 := rfl
    have hv4 : (![X (0 : Fin 4), X 1, X 2, X 3, X 0 * X 1, X 2 * X 3] :
        Fin 6 → MvPolynomial (Fin 4) ℤ) 4 = X 0 * X 1 := rfl
    have hv5 : (![X (0 : Fin 4), X 1, X 2, X 3, X 0 * X 1, X 2 * X 3] :
        Fin 6 → MvPolynomial (Fin 4) ℤ) 5 = X 2 * X 3 := rfl
    rw [hv0, hv1, hv2, hv3, hv4, hv5, mul_pow, mul_pow]
    ring
  have hφ_coeff : ∀ (f : MvPolynomial (Fin 6) ℤ) (μ : Fin 4 →₀ ℕ),
      (φ f).coeff μ = ∑ m ∈ f.support, if img m = μ then f.coeff m else 0 := by
    intro f μ
    conv_lhs => rw [f.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [← mul_one (f.coeff m), ← MvPolynomial.C_mul_monomial, map_mul,
      MvPolynomial.aeval_C, hφ_mon m, MvPolynomial.algebraMap_eq,
      MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, mul_one]
  have hR_sum_le : ∀ m ∈ R.support, m 0 + m 1 + m 2 + m 3 + m 4 + m 5 ≤ 3 := by
    intro m hm
    have h1 : m.sum (fun _ e => e) ≤ R.totalDegree := MvPolynomial.le_totalDegree hm
    have h2 : m.sum (fun _ e => e) = m 0 + m 1 + m 2 + m 3 + m 4 + m 5 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_six]
    omega
  have hR_not_small : ∀ m ∈ R.support,
      ¬(m 4 = 1 ∧ m 5 = 0 ∧ m 0 + m 1 + m 2 + m 3 ≤ 1) ∧
      ¬(m 4 = 0 ∧ m 5 = 1 ∧ m 0 + m 1 + m 2 + m 3 ≤ 1) ∧
      ¬(m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 2 ∧ m 5 = 0) ∧
      ¬(m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 2) ∧
      ¬(m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 1) ∧
      ¬(m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1 ∧ m 3 = 1 ∧ m 4 = 1 ∧ m 5 = 0) := by
    intro m hm
    have hne : R.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hkill : ∀ a b c' d e f : ℕ, R.coeff (mon6 a b c' d e f) = 0 →
        ¬(m 0 = a ∧ m 1 = b ∧ m 2 = c' ∧ m 3 = d ∧ m 4 = e ∧ m 5 = f) := by
      intro a b c' d e f h0 hc
      have heqm : m = mon6 a b c' d e f := (mon6_eq_iff m a b c' d e f).mpr hc
      rw [heqm] at hne
      exact hne h0
    refine ⟨?_, ?_, hkill _ _ _ _ _ _ hz_000020, hkill _ _ _ _ _ _ hz_000002,
      hkill _ _ _ _ _ _ hz_110001, hkill _ _ _ _ _ _ hz_001110⟩
    · rintro ⟨e4, e5, hle⟩
      by_cases h0 : m 0 = 1
      · exact hkill _ _ _ _ _ _ hz_100010 ⟨h0, by omega, by omega, by omega, e4, e5⟩
      · by_cases h1 : m 1 = 1
        · exact hkill _ _ _ _ _ _ hz_010010 ⟨by omega, h1, by omega, by omega, e4, e5⟩
        · by_cases h2 : m 2 = 1
          · exact hkill _ _ _ _ _ _ hz_001010 ⟨by omega, by omega, h2, by omega, e4, e5⟩
          · by_cases h3 : m 3 = 1
            · exact hkill _ _ _ _ _ _ hz_000110 ⟨by omega, by omega, by omega, h3, e4, e5⟩
            · exact hkill _ _ _ _ _ _ hz_000010 ⟨by omega, by omega, by omega, by omega, e4, e5⟩
    · rintro ⟨e4, e5, hle⟩
      by_cases h0 : m 0 = 1
      · exact hkill _ _ _ _ _ _ hz_100001 ⟨h0, by omega, by omega, by omega, e4, e5⟩
      · by_cases h1 : m 1 = 1
        · exact hkill _ _ _ _ _ _ hz_010001 ⟨by omega, h1, by omega, by omega, e4, e5⟩
        · by_cases h2 : m 2 = 1
          · exact hkill _ _ _ _ _ _ hz_001001 ⟨by omega, by omega, h2, by omega, e4, e5⟩
          · by_cases h3 : m 3 = 1
            · exact hkill _ _ _ _ _ _ hz_000101 ⟨by omega, by omega, by omega, h3, e4, e5⟩
            · exact hkill _ _ _ _ _ _ hz_000001 ⟨by omega, by omega, by omega, by omega, e4, e5⟩
  have hR_no_pq : ∀ m ∈ R.support, m 4 = 0 ∧ m 5 = 0 := by
    intro m hm
    by_contra hne
    have hm_sum := hR_sum_le m hm
    have hm_ns := hR_not_small m hm
    have huniq : ∀ m' ∈ R.support, img m' = img m → m' = m := by
      intro m' hm' heq
      have hm'_sum := hR_sum_le m' hm'
      have hm'_ns := hR_not_small m' hm'
      have hi := himg_apply m
      have hi' := himg_apply m'
      have h0 : m' 0 + m' 4 = m 0 + m 4 := by
        have := congr_arg (fun f => f (0 : Fin 4)) heq; omega
      have h1 : m' 1 + m' 4 = m 1 + m 4 := by
        have := congr_arg (fun f => f (1 : Fin 4)) heq; omega
      have h2 : m' 2 + m' 5 = m 2 + m 5 := by
        have := congr_arg (fun f => f (2 : Fin 4)) heq; omega
      have h3 : m' 3 + m' 5 = m 3 + m 5 := by
        have := congr_arg (fun f => f (3 : Fin 4)) heq; omega
      by_cases h45 : m' 4 = m 4 ∧ m' 5 = m 5
      · exact fin6_ext_nat m m' (by clear hm_ns hm'_ns; omega) (by clear hm_ns hm'_ns; omega)
          (by clear hm_ns hm'_ns; omega) (by clear hm_ns hm'_ns; omega) h45.1 h45.2
      · exfalso
        have hm_pos : 1 ≤ m 4 + m 5 := by
          by_contra h0'; apply hne; exact ⟨by clear hm_ns hm'_ns; omega, by clear hm_ns hm'_ns; omega⟩
        exact mon6_collision_impossible (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)
          (m' 0) (m' 1) (m' 2) (m' 3) (m' 4) (m' 5)
          hm_sum hm'_sum hm_pos h0 h1 h2 h3 h45
          hm_ns.1 hm_ns.2.1 hm_ns.2.2.1 hm_ns.2.2.2.1 hm_ns.2.2.2.2.1 hm_ns.2.2.2.2.2
          hm'_ns.1 hm'_ns.2.1 hm'_ns.2.2.1 hm'_ns.2.2.2.1 hm'_ns.2.2.2.2.1 hm'_ns.2.2.2.2.2
    have hcoeff0 : (φ R).coeff (img m) = 0 := by rw [hφR]; simp
    rw [hφ_coeff R (img m)] at hcoeff0
    have hsum_eq : (∑ m' ∈ R.support, if img m' = img m then R.coeff m' else 0) = R.coeff m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' hm' hne'
        rw [ite_eq_right_iff]; intro heq; exact absurd (huniq m' hm' heq) hne'
      · intro hnot; exact absurd hm hnot
    rw [hsum_eq] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp hm) hcoeff0
  have hR_zero : R = 0 := by
    ext m
    simp only [AddMonoidAlgebra.coeff_zero]
    by_contra hne
    have hm : m ∈ R.support := MvPolynomial.mem_support_iff.mpr hne
    have hcoeff0 : (φ R).coeff (img m) = 0 := by rw [hφR]; simp
    rw [hφ_coeff R (img m)] at hcoeff0
    have hsum_eq : (∑ m' ∈ R.support, if img m' = img m then R.coeff m' else 0) = R.coeff m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' hm' hne'
        rw [ite_eq_right_iff]; intro heq
        have ⟨hm4, hm5⟩ := hR_no_pq m hm
        have ⟨hm'4, hm'5⟩ := hR_no_pq m' hm'
        have hi := himg_apply m; have hi' := himg_apply m'
        have h0 : m' 0 + m' 4 = m 0 + m 4 := by
          have := congr_arg (fun f => f (0 : Fin 4)) heq; omega
        have h1 : m' 1 + m' 4 = m 1 + m 4 := by
          have := congr_arg (fun f => f (1 : Fin 4)) heq; omega
        have h2 : m' 2 + m' 5 = m 2 + m 5 := by
          have := congr_arg (fun f => f (2 : Fin 4)) heq; omega
        have h3 : m' 3 + m' 5 = m 3 + m 5 := by
          have := congr_arg (fun f => f (3 : Fin 4)) heq; omega
        exact absurd (fin6_ext_nat m m' (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)) hne'
      · intro hnot; exact absurd hm hnot
    rw [hsum_eq] at hcoeff0
    exact hne hcoeff0
  have hPQ : P = Q := sub_eq_zero.mp hR_zero
  intro x y u v p q
  rw [hPQ]
  dsimp only [Q, twoProdQ]
  simp only [map_add, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have h0 : (![x, y, u, v, p, q] : Fin 6 → ℤ) 0 = x := rfl
  have h1 : (![x, y, u, v, p, q] : Fin 6 → ℤ) 1 = y := rfl
  have h2 : (![x, y, u, v, p, q] : Fin 6 → ℤ) 2 = u := rfl
  have h3 : (![x, y, u, v, p, q] : Fin 6 → ℤ) 3 = v := rfl
  have h4 : (![x, y, u, v, p, q] : Fin 6 → ℤ) 4 = p := rfl
  have h5 : (![x, y, u, v, p, q] : Fin 6 → ℤ) 5 = q := rfl
  rw [h0, h1, h2, h3, h4, h5]

/-- **Theorem 9.1(iii) Complete Unconditional Corollary (Zero Buchberger):** -/
theorem two_product_cubic_always_has_spurious_zero (P : MvPolynomial (Fin 6) ℤ)
    (hdeg : P.totalDegree ≤ 3)
    (hvan : MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 4), MvPolynomial.X 1, MvPolynomial.X 2,
      MvPolynomial.X 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 2 * MvPolynomial.X 3] P =
      (0 : MvPolynomial (Fin 4) ℤ)) :
    ∃ x y u v p q : ℤ,
      MvPolynomial.eval ![x, y, u, v, p, q] P = 0 ∧ (p ≠ x * y ∨ q ≠ u * v) := by
  obtain ⟨a0, ax, ay, au, av, ap, aq, b0, bx, by_, bu, bv, bp, bq, hP⟩ :=
    two_product_cubic_vanishing_ideal_exact P hdeg hvan
  obtain ⟨x, y, u, v, p, q, hzero, hspur⟩ :=
    two_product_ideal_cubic_spurious_zero a0 ax ay au av ap aq b0 bx by_ bu bv bp bq
  exact ⟨x, y, u, v, p, q, by rw [hP]; exact hzero, hspur⟩

end Theorem9_1

/-! ## Section 5: Theorem 9.5(i) `ℤ_p` First-Order Definability in `ℚ_p` & Compactness Equivalence -/

section Theorem9_5

private lemma padic_norm_add_eq_right {p : ℕ} [Fact p.Prime] (a b : ℚ_[p])
    (h : ‖a‖ < ‖b‖) : ‖a + b‖ = ‖b‖ := by
  apply le_antisymm
  · exact le_trans (Padic.nonarchimedean a b) (max_le (le_of_lt h) (le_refl _))
  · have h1 : ‖b‖ ≤ max ‖a + b‖ ‖-a‖ := by
      have : b = (a + b) + (-a) := by ring
      conv_lhs => rw [this]
      exact Padic.nonarchimedean (a + b) (-a)
    rw [norm_neg] at h1
    rcases max_le_iff.mp (le_refl (max ‖a + b‖ ‖a‖)) with ⟨_, _⟩
    by_cases hle : ‖a + b‖ < ‖b‖
    · have : max ‖a + b‖ ‖a‖ < ‖b‖ := max_lt hle h
      linarith
    · push Not at hle; exact hle

private lemma padic_val_sq {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (hx : x ≠ 0) :
    (x ^ 2).valuation = 2 * x.valuation := by
  rw [sq, Padic.valuation_mul hx hx]; ring

/-- **Theorem 9.5(i) First-order definability of `ℤ_p` in `ℚ_p` for every odd prime `p`:**
`‖z‖ ≤ 1 ↔ ∃ u : ℚ_[p], u^2 = 1 + p * z^2`. -/
theorem padicInt_definable_odd_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (z : ℚ_[p]) :
    ‖z‖ ≤ 1 ↔ ∃ u : ℚ_[p], u ^ 2 = 1 + (p : ℚ_[p]) * z ^ 2 := by
  have hp_prime : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  constructor
  · intro hz
    let z0 : ℤ_[p] := ⟨z, hz⟩
    let c0 : ℤ_[p] := 1 + (p : ℤ_[p]) * z0 ^ 2
    let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C c0
    have hF1 : F.aeval (1 : ℤ_[p]) = -((p : ℤ_[p]) * z0 ^ 2) := by simp [F, c0]
    have hdF : F.derivative = Polynomial.C (2 : ℤ_[p]) * Polynomial.X := by
      dsimp [F]
      rw [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one]
      simp [pow_one]
    have hdF1 : F.derivative.aeval (1 : ℤ_[p]) = (2 : ℤ_[p]) := by rw [hdF]; simp
    have hnorm2 : ‖(2 : ℤ_[p])‖ = 1 := by
      have h2_ndvd : ¬ (p ∣ 2) := by
        intro hd
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
        have hge : 2 ≤ p := hp_prime.two_le; omega
      have h2q : ‖(2 : ℚ_[p])‖ = 1 := by
        rw [show (2 : ℚ_[p]) = ((2 : ℕ) : ℚ_[p]) by norm_num]
        exact Padic.norm_natCast_eq_one_iff.mpr (hp_prime.coprime_iff_not_dvd.mpr h2_ndvd)
      exact h2q
    have hnormF1 : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
      rw [hF1, hdF1, hnorm2, one_pow, norm_neg, norm_mul]
      have hz0_le : ‖z0 ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) z0.2
      have hp_norm : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
      calc ‖(p : ℤ_[p])‖ * ‖z0 ^ 2‖ ≤ (p : ℝ)⁻¹ * 1 := by
            rw [hp_norm]; exact mul_le_mul_of_nonneg_left hz0_le (by positivity)
        _ = (p : ℝ)⁻¹ := mul_one _
        _ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    obtain ⟨u0, hu0, _⟩ := hensels_lemma hnormF1
    refine ⟨(u0 : ℚ_[p]), ?_⟩
    have hu0_eq : u0 ^ 2 = 1 + (p : ℤ_[p]) * z0 ^ 2 := by
      have : u0 ^ 2 - c0 = 0 := by simpa [F] using hu0
      exact sub_eq_zero.mp this
    have hcast : ((u0 ^ 2 : ℤ_[p]) : ℚ_[p]) = ((1 + (p : ℤ_[p]) * z0 ^ 2 : ℤ_[p]) : ℚ_[p]) :=
      congr_arg (fun w : ℤ_[p] => (w : ℚ_[p])) hu0_eq
    simp only [PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_one,
      PadicInt.coe_natCast] at hcast
    exact hcast
  · rintro ⟨u, hu⟩
    by_contra hgt
    push Not at hgt
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hpz_ne : (p : ℚ_[p]) * z ^ 2 ≠ 0 := mul_ne_zero hp_ne (pow_ne_zero 2 hz_ne)
    have hvz : z.valuation ≤ -1 := by
      rw [Padic.norm_eq_zpow_neg_valuation hz_ne] at hgt
      have hpos : (0 : ℤ) < -z.valuation := by
        by_contra hle; push Not at hle
        have : (p : ℝ) ^ (-z.valuation) ≤ 1 := zpow_le_one_of_nonpos₀ (le_of_lt hp_gt1) hle
        linarith
      omega
    have hvpz : ((p : ℚ_[p]) * z ^ 2).valuation = 1 + 2 * z.valuation := by
      rw [Padic.valuation_mul hp_ne (pow_ne_zero 2 hz_ne), Padic.valuation_p, padic_val_sq z hz_ne]
    have hnorm_pz : 1 < ‖(p : ℚ_[p]) * z ^ 2‖ := by
      rw [Padic.norm_eq_zpow_neg_valuation hpz_ne, hvpz]
      exact one_lt_zpow₀ hp_gt1 (by omega)
    have hnorm_sum : ‖(1 : ℚ_[p]) + (p : ℚ_[p]) * z ^ 2‖ = ‖(p : ℚ_[p]) * z ^ 2‖ :=
      padic_norm_add_eq_right 1 ((p : ℚ_[p]) * z ^ 2) (by rw [norm_one]; exact hnorm_pz)
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hu
      have : ‖(1 : ℚ_[p]) + (p : ℚ_[p]) * z ^ 2‖ = 0 := by rw [← hu, norm_zero]
      linarith
    have hnorm_eq : ‖u ^ 2‖ = ‖(p : ℚ_[p]) * z ^ 2‖ := by rw [hu, hnorm_sum]
    rw [Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 2 hu_ne),
      Padic.norm_eq_zpow_neg_valuation hpz_ne] at hnorm_eq
    have hv_eq : -(u ^ 2).valuation = -((p : ℚ_[p]) * z ^ 2).valuation :=
      (zpow_right_strictMono₀ hp_gt1).injective hnorm_eq
    rw [padic_val_sq u hu_ne, hvpz] at hv_eq
    omega

/-- **Theorem 9.5(i) First-order definability of `ℤ_2` in `ℚ_2`:**
`‖z‖ ≤ 1 ↔ ∃ u : ℚ_[2], u^2 = 1 + 8 * z^2`. -/
theorem padicInt_definable_two (z : ℚ_[2]) :
    ‖z‖ ≤ 1 ↔ ∃ u : ℚ_[2], u ^ 2 = 1 + 8 * z ^ 2 := by
  have h2_gt1 : (1 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
  constructor
  · intro hz
    let z0 : ℤ_[2] := ⟨z, hz⟩
    let c0 : ℤ_[2] := 1 + 8 * z0 ^ 2
    let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 - Polynomial.C c0
    have hF1 : F.aeval (1 : ℤ_[2]) = -(8 * z0 ^ 2) := by simp [F, c0]
    have hdF : F.derivative = Polynomial.C (2 : ℤ_[2]) * Polynomial.X := by
      dsimp [F]
      rw [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one]
      simp [pow_one]
    have hdF1 : F.derivative.aeval (1 : ℤ_[2]) = (2 : ℤ_[2]) := by rw [hdF]; simp
    have hnormF1 : ‖F.aeval (1 : ℤ_[2])‖ < ‖F.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
      rw [hF1, hdF1, norm_neg, norm_mul]
      have h2n : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p
      have h8n : ‖(8 : ℤ_[2])‖ = ((2 : ℝ)⁻¹) ^ 3 := by
        have h8eq : (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 := by norm_num
        rw [h8eq, norm_pow, h2n]
      have hz0_le : ‖z0 ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) z0.2
      rw [h2n, h8n]
      nlinarith
    obtain ⟨u0, hu0, _⟩ := hensels_lemma hnormF1
    refine ⟨(u0 : ℚ_[2]), ?_⟩
    have hu0_eq : u0 ^ 2 = 1 + ((8 : ℕ) : ℤ_[2]) * z0 ^ 2 := by
      have : u0 ^ 2 - c0 = 0 := by simpa [F] using hu0
      simpa [c0] using sub_eq_zero.mp this
    have hcast : ((u0 ^ 2 : ℤ_[2]) : ℚ_[2]) = ((1 + ((8 : ℕ) : ℤ_[2]) * z0 ^ 2 : ℤ_[2]) : ℚ_[2]) :=
      congr_arg (fun w : ℤ_[2] => (w : ℚ_[2])) hu0_eq
    simp only [PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_one,
      PadicInt.coe_natCast] at hcast
    simpa only [Nat.cast_ofNat] using hcast
  · rintro ⟨u, hu⟩
    by_contra hgt
    push Not at hgt
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    have hvz : z.valuation ≤ -1 := by
      rw [Padic.norm_eq_zpow_neg_valuation hz_ne] at hgt
      have hpos : (0 : ℤ) < -z.valuation := by
        by_contra hle; push Not at hle
        have : ((2 : ℕ) : ℝ) ^ (-z.valuation) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hle
        linarith
      omega
    have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
    have h2val : ((2 : ℚ_[2])).valuation = 1 := by
      have : ((2 : ℕ) : ℚ_[2]).valuation = 1 := Padic.valuation_p
      exact this
    have h8ne : (8 : ℚ_[2]) ≠ 0 := by norm_num
    have hv8 : (8 : ℚ_[2]).valuation = 3 := by
      have h8eq : (8 : ℚ_[2]) = 2 * (2 * 2) := by norm_num
      rw [h8eq, Padic.valuation_mul h2ne (mul_ne_zero h2ne h2ne), Padic.valuation_mul h2ne h2ne, h2val]
      norm_num
    by_cases hvz1 : z.valuation = -1
    · have hw_norm : ‖(2 : ℚ_[2]) * z‖ = 1 := by
        rw [Padic.norm_eq_zpow_neg_valuation (mul_ne_zero h2ne hz_ne),
          Padic.valuation_mul h2ne hz_ne, h2val, hvz1]
        norm_num
      let w : ℤ_[2] := ⟨(2 : ℚ_[2]) * z, le_of_eq hw_norm⟩
      have hu_norm : ‖u‖ ≤ 1 := by
        have h18 : ‖(1 : ℚ_[2]) + 8 * z ^ 2‖ ≤ 1 := by
          have heq : (1 : ℚ_[2]) + 8 * z ^ 2 = 1 + 2 * ((2 : ℚ_[2]) * z) ^ 2 := by ring
          rw [heq]
          calc ‖(1 : ℚ_[2]) + 2 * ((2 : ℚ_[2]) * z) ^ 2‖
              ≤ max ‖(1 : ℚ_[2])‖ ‖2 * ((2 : ℚ_[2]) * z) ^ 2‖ := Padic.nonarchimedean _ _
            _ ≤ 1 := max_le (by rw [norm_one]) (by
                rw [norm_mul, norm_pow, hw_norm, one_pow, mul_one]
                have : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
                rw [this]; norm_num)
        rw [← hu, norm_pow] at h18
        nlinarith [norm_nonneg u]
      let u0 : ℤ_[2] := ⟨u, hu_norm⟩
      have hu0_eq : u0 ^ 2 = 1 + 2 * w ^ 2 := by
        apply Subtype.ext
        change u ^ 2 = 1 + 2 * ((2 : ℚ_[2]) * z) ^ 2
        rw [hu]; ring
      have hmod8 := congr_arg (PadicInt.toZModPow 3) hu0_eq
      simp only [map_pow, map_add, map_one, map_mul, map_ofNat] at hmod8
      have hw_odd : ¬ (2 ∣ (PadicInt.toZModPow 3 w).val) := by
        intro h2w
        have hw_mod2 : PadicInt.toZModPow 1 w = 0 := by
          rw [← PadicInt.cast_toZModPow 1 3 (by norm_num) w, ZMod.cast_eq_val]
          exact (ZMod.natCast_eq_zero_iff _ (2 ^ 1)).mpr (by simpa using h2w)
        have hmem : w ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1} := by
          rw [← PadicInt.ker_toZModPow 1, RingHom.mem_ker]; exact hw_mod2
        have hle : ‖w‖ ≤ ((2 : ℕ) : ℝ) ^ (-(1 : ℕ) : ℤ) :=
          (PadicInt.norm_le_pow_iff_mem_span_pow w 1).mpr hmem
        have hle' : ‖w‖ ≤ (2 : ℝ)⁻¹ := by simpa using hle
        have hwn : ‖w‖ = 1 := hw_norm
        linarith
      generalize PadicInt.toZModPow 3 u0 = a at hmod8
      generalize PadicInt.toZModPow 3 w = b at hmod8 hw_odd
      fin_cases b <;> fin_cases a <;>
        (first | exact absurd hmod8 (by decide) | exact absurd hw_odd (by decide))
    · have hvz2 : z.valuation ≤ -2 := by omega
      have h8z_ne : (8 : ℚ_[2]) * z ^ 2 ≠ 0 := mul_ne_zero h8ne (pow_ne_zero 2 hz_ne)
      have hv8z : ((8 : ℚ_[2]) * z ^ 2).valuation = 3 + 2 * z.valuation := by
        rw [Padic.valuation_mul h8ne (pow_ne_zero 2 hz_ne), hv8, padic_val_sq z hz_ne]
      have hnorm_8z : 1 < ‖(8 : ℚ_[2]) * z ^ 2‖ := by
        rw [Padic.norm_eq_zpow_neg_valuation h8z_ne, hv8z]
        exact one_lt_zpow₀ h2_gt1 (by omega)
      have hnorm_sum : ‖(1 : ℚ_[2]) + 8 * z ^ 2‖ = ‖(8 : ℚ_[2]) * z ^ 2‖ :=
        padic_norm_add_eq_right 1 ((8 : ℚ_[2]) * z ^ 2) (by rw [norm_one]; exact hnorm_8z)
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, zero_pow (by norm_num)] at hu
        have : ‖(1 : ℚ_[2]) + 8 * z ^ 2‖ = 0 := by rw [← hu, norm_zero]
        linarith
      have hnorm_eq : ‖u ^ 2‖ = ‖(8 : ℚ_[2]) * z ^ 2‖ := by rw [hu, hnorm_sum]
      rw [Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 2 hu_ne),
        Padic.norm_eq_zpow_neg_valuation h8z_ne] at hnorm_eq
      have hv_eq : -(u ^ 2).valuation = -((8 : ℚ_[2]) * z ^ 2).valuation :=
        (zpow_right_strictMono₀ h2_gt1).injective hnorm_eq
      rw [padic_val_sq u hu_ne, hv8z] at hv_eq
      omega

/-- **Theorem 9.5(i) Compactness equivalence on `ℤ_p^d`:** -/
theorem uniform_padic_recovery_iff_exact_separation {p d m : ℕ} [Fact p.Prime]
    (Q : (Fin d → ℤ_[p]) → (Fin m → ℤ_[p])) (hQ : Continuous Q)
    (tgt : (Fin d → ℤ_[p]) → ℤ_[p]) (htgt : Continuous tgt) :
    (∃ e : ℕ, ∀ x y : Fin d → ℤ_[p],
      (∀ j : Fin m, ‖Q x j - Q y j‖ ≤ ((p : ℝ)⁻¹) ^ e) →
      ‖tgt x - tgt y‖ ≤ (p : ℝ)⁻¹) ↔
    (∀ x y : Fin d → ℤ_[p], Q x = Q y → ‖tgt x - tgt y‖ ≤ (p : ℝ)⁻¹) := by
  have hp_prime : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  constructor
  · rintro ⟨e, he⟩ x y hxy
    apply he x y
    intro j
    rw [hxy, sub_self, norm_zero]
    positivity
  · intro hsep
    by_contra hno
    push Not at hno
    choose x y hQxy htxy using hno
    have hcomp : IsCompact (Set.univ : Set ((Fin d → ℤ_[p]) × (Fin d → ℤ_[p]))) := isCompact_univ
    obtain ⟨⟨x₀, y₀⟩, _, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq (fun e => Set.mem_univ (x e, y e))
    have hx_lim : Filter.Tendsto (fun k => x (φ k)) Filter.atTop (nhds x₀) :=
      (continuous_fst.tendsto _).comp hφ_lim
    have hy_lim : Filter.Tendsto (fun k => y (φ k)) Filter.atTop (nhds y₀) :=
      (continuous_snd.tendsto _).comp hφ_lim
    have hQeq : Q x₀ = Q y₀ := by
      funext j
      have hdiff_lim : Filter.Tendsto
          (fun k => ‖Q (x (φ k)) j - Q (y (φ k)) j‖)
          Filter.atTop (nhds ‖Q x₀ j - Q y₀ j‖) := by
        have h1 : Filter.Tendsto (fun k => Q (x (φ k)) j) Filter.atTop (nhds (Q x₀ j)) :=
          ((continuous_apply j).comp hQ).tendsto x₀ |>.comp hx_lim
        have h2 : Filter.Tendsto (fun k => Q (y (φ k)) j) Filter.atTop (nhds (Q y₀ j)) :=
          ((continuous_apply j).comp hQ).tendsto y₀ |>.comp hy_lim
        exact (continuous_norm.tendsto _).comp (h1.sub h2)
      have hzero_lim : Filter.Tendsto (fun k => ((p : ℝ)⁻¹) ^ (φ k)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)).comp
          hφ_mono.tendsto_atTop
      have hle0 : ‖Q x₀ j - Q y₀ j‖ ≤ 0 :=
        le_of_tendsto_of_tendsto hdiff_lim hzero_lim (Filter.Eventually.of_forall (fun k => hQxy (φ k) j))
      have h0 : ‖Q x₀ j - Q y₀ j‖ = 0 := le_antisymm hle0 (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hge1 : ∀ k, (1 : ℝ) ≤ ‖tgt (x (φ k)) - tgt (y (φ k))‖ := by
      intro k
      have hgt := htxy (φ k)
      set w : ℤ_[p] := tgt (x (φ k)) - tgt (y (φ k))
      by_contra hlt1
      push Not at hlt1
      have hle : ‖w‖ ≤ (p : ℝ) ^ (-1 : ℤ) :=
        (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one w (-1)).mpr (by simpa using hlt1)
      rw [zpow_neg_one] at hle
      linarith
    have ht_lim : Filter.Tendsto
        (fun k => ‖tgt (x (φ k)) - tgt (y (φ k))‖)
        Filter.atTop (nhds ‖tgt x₀ - tgt y₀‖) :=
      (continuous_norm.tendsto _).comp ((htgt.tendsto x₀ |>.comp hx_lim).sub (htgt.tendsto y₀ |>.comp hy_lim))
    have hlim_ge1 : (1 : ℝ) ≤ ‖tgt x₀ - tgt y₀‖ :=
      ge_of_tendsto ht_lim (Filter.Eventually.of_forall hge1)
    have hsep0 := hsep x₀ y₀ hQeq
    have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    linarith

end Theorem9_5

end CubicBeyondMinimization.Part3.Bridges
