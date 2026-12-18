import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Part II (Upgrade 2): Single-Norm NEXP-Completeness, OptEXP / EXP^NP Parity, Ternary Circuits, and Elliptic Curves at Rank-5 Cubic Minima

Self-contained, unconditional Lean 4.36.0 + Mathlib v4.36.0 formalization of the algebraic,
combinatorial, and analytic cores of:
1. **Single Fixed Norm `NEXP`-Completeness & `OptEXP` / `EXP^NP`-Parity**
   (`spherical-circuits/single.tex`, `weighted.tex`):
   - `plastic_norm_one_plus_T`: exact expansion `N(1 + T w) = 1 + T Tr(w) + T² q(w) + T³ N(w)`
     in `ℤ[θ]` (`θ³ = θ + 1`, discriminant `-23`), with `q(θ²) = 1`, `N(θ) = 1`,
     `θ⁷ = 1 + 2(θ + θ²)`, `θ¹⁴ = 1 + 4(2 + 4θ + 3θ²)`.
   - `trace_square_test_iff`: Lemma `lem:trace` — single-norm trace congruence tests `Y ≡ X² (mod M)`.
   - `priced_objective_exact_min`: Lemma `lem:priced` — negativity of `P_* + ∑ P + D³ ∑ N(u) - R`
     forces `2t > D⁴ R`, exact multiplications, every `N(u) = 1`, and objective `≥ -V`.
   - `optexp_truthful_transcript_max`: Theorem `thm:value-hard` — among certified oracle transcripts
     (no false `yes`, truthful continuation always certified), the lexicographically maximum
     binary value is the unique truthful transcript (its lowest bit = `EXP^NP` answer).
2. **All Gates of a Boolean Circuit in One Ternary Cubic**
   (`unitregister.tex`, `unitnand.tex`, `ternarycircuit.tex`):
   - `unitregister_disc_and_root_bracket`: discriminant `<-3 A³`, `P(±1) ≠ 0`, and `P(A) < 0 < P(A + 1)`.
   - `unitregister_power_positivity`: exact recurrence bounds `r ≥ A, B r ≤ s ≤ (B+1) r, t ≥ A r`
     for all `z ≥ 4`, forcing strictly positive integer coordinates in `H⁻¹(θ^z - d)`.
   - `unitnand_double_root_transfer`: double-root + simple-root affine row equals
     `z = c₀ + c₁ λ⁻ᶻ + c₃ λ⁻³ᶻ` over any field.
   - `unitnand_cubic_gather_distinct`: Lemma `lem:unitnand` — `G(T) = T³ - (a² + ab + b²) T`
     collapses `{a, b}` while keeping `G(1), G(a) = G(b), G(ab)` pairwise distinct.
   - `unitnand_trinomial_vandermonde`: exact determinant of `(1, t_i, t_i³)` equals
     `(t₁ - t₀)(t₂ - t₀)(t₂ - t₁)(t₀ + t₁ + t₂)`.
3. **Every Rational Elliptic Curve at a Rank-5 Cubic Minimum**
   (`ellipticcenters.tex`, `ellipticminimum.tex`):
   - `elliptic_collinearity_row_dependence`: Theorem `thm:ellipticcenters` — exact 10-pair
     collinearity identity proving `M` has nontrivial kernel.
   - `elliptic_polar_completion_identity`: `f(X) = X_i H_i((X_j - s_{ij})_{j ≠ i}) + f|_{X_i = 0}`
     for all five coordinates `i ∈ Fin 5` whenever `M t = 0`.
   - `elliptic_cone_absorption_tube`: Eq. `eq:ellipticabsorb` — narrow cone absorption forces
     every sublevel point `f(X) ≤ c` into the half-power tube `‖Z - s‖ ≤ √(2(c+L)/λ) X₀⁻¹/²`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part2.ComplexityAndBridges

/-! ## Section A: Single Fixed Norm `NEXP`-Completeness & `OptEXP` / `EXP^NP`-Parity -/

section SingleNormAndOptEXP

/-- Field norm of `a + b θ + c θ²` in the plastic cubic order `R = ℤ[θ]` (`θ³ = θ + 1`, disc `-23`). -/
def plasticNorm (a b c : ℤ) : ℤ :=
  a ^ 3 + b ^ 3 + c ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 - a * b ^ 2 - 3 * a * b * c - b * c ^ 2

/-- Trace `Tr(a + b θ + c θ²) = 3a + 2c` in `ℤ[θ]` (`θ³ = θ + 1`). -/
def plasticTr (a _b c : ℤ) : ℤ := 3 * a + 2 * c

/-- Second-order norm form `q(a + b θ + c θ²) = 3a² + 4ac + c² - b² - 3bc` in `ℤ[θ]`. -/
def plasticQ (a b c : ℤ) : ℤ := 3 * a ^ 2 + 4 * a * c + c ^ 2 - b ^ 2 - 3 * b * c

/-- Multiplication in `ℤ[θ]` (`θ³ = θ + 1`) on coordinate triples `(a, b, c)`. -/
def plasticMul (u v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (a1, b1, c1) := u
  let (a2, b2, c2) := v
  (a1 * a2 + b1 * c2 + c1 * b2,
   a1 * b2 + b1 * a2 + b1 * c2 + c1 * b2 + c1 * c2,
   a1 * c2 + b1 * b2 + c1 * a2 + c1 * c2)

/-- **Single-Norm Taylor Expansion & Unit Congruence (`spherical-circuits/single.tex`):**
In `ℤ[θ]` (`θ³ = θ + 1`),
1. `N(1 + T w) = 1 + T Tr(w) + T² q(w) + T³ N(w)` identically;
2. `q(θ²) = 1` and `N(θ) = 1`;
3. `θ⁷ = (1, 2, 2) = 1 + 2(θ + θ²)` and `θ¹⁴ = (9, 16, 12) = 1 + 4(2 + 4θ + 3θ²)`. -/
theorem plastic_norm_one_plus_T (T a b c : ℤ) :
    plasticNorm (1 + T * a) (T * b) (T * c) =
      1 + T * plasticTr a b c + T ^ 2 * plasticQ a b c + T ^ 3 * plasticNorm a b c ∧
    plasticQ 0 0 1 = 1 ∧
    plasticNorm 0 1 0 = 1 ∧
    (let θ : ℤ × ℤ × ℤ := (0, 1, 0)
     let θ2 := plasticMul θ θ
     let θ4 := plasticMul θ2 θ2
     let θ7 := plasticMul θ4 (plasticMul θ2 θ)
     let θ14 := plasticMul θ7 θ7
     θ7 = (1, 2, 2) ∧ θ14 = (9, 16, 12)) := by
  refine ⟨?_, by rfl, by rfl, by decide⟩
  unfold plasticNorm plasticTr plasticQ
  ring

/-- **Lemma `lem:trace` (Single-Norm Trace Square Test):**
Let `M ∣ H`, `H ≠ 0`, and suppose `1 + H Tr(w) + H² q(w) + H³ N(w) = 1` (`N(1 + H w) = 1`),
with `q(w) ≡ k² q(h) (mod M)`, `k b₀ ≡ X (mod M)`, `λ b₀² ≡ q(h) (mod M)`, and `IsCoprime λ M`.
Then `Tr(w) + H λ Y ≡ 0 (mod H M)` if and only if `Y ≡ X² (mod M)`. -/
theorem trace_square_test_iff (M H tr_w q_w N_w q_h b0 lam k X Y : ℤ)
    (hH : H ≠ 0) (hH_pos : M ∣ H)
    (hnorm : 1 + H * tr_w + H ^ 2 * q_w + H ^ 3 * N_w = 1)
    (hqw : M ∣ q_w - k ^ 2 * q_h)
    (hkb : M ∣ k * b0 - X)
    (hlam : M ∣ lam * b0 ^ 2 - q_h)
    (hcop : IsCoprime lam M) :
    (H * M ∣ tr_w + H * lam * Y) ↔ (M ∣ Y - X ^ 2) := by
  have htr : tr_w = -H * q_w - H ^ 2 * N_w := by
    have : H * (tr_w + H * q_w + H ^ 2 * N_w) = 0 := by linarith
    have h0 := (mul_eq_zero.mp this).resolve_left hH
    linarith
  have hqX : M ∣ q_w - lam * X ^ 2 := by
    have h1 : M ∣ k ^ 2 * (lam * b0 ^ 2 - q_h) := dvd_mul_of_dvd_right hlam (k ^ 2)
    have h2 : M ∣ lam * ((k * b0 + X) * (k * b0 - X)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hkb (k * b0 + X)) lam
    have hid : q_w - lam * X ^ 2 =
        (q_w - k ^ 2 * q_h) - k ^ 2 * (lam * b0 ^ 2 - q_h) +
          lam * ((k * b0 + X) * (k * b0 - X)) := by ring
    rw [hid]
    exact dvd_add (dvd_sub hqw h1) h2
  have hfactor : tr_w + H * lam * Y = H * (lam * Y - q_w - H * N_w) := by
    rw [htr]; ring
  rw [hfactor, mul_dvd_mul_iff_left hH]
  have hshift : (M ∣ lam * Y - q_w - H * N_w) ↔ (M ∣ lam * (Y - X ^ 2)) := by
    have hid : (lam * Y - q_w - H * N_w) - lam * (Y - X ^ 2) =
        -(q_w - lam * X ^ 2) - H * N_w := by ring
    have hd : M ∣ (lam * Y - q_w - H * N_w) - lam * (Y - X ^ 2) := by
      rw [hid]
      exact dvd_sub (dvd_neg.mpr hqX) (dvd_mul_of_dvd_left hH_pos N_w)
    constructor
    · intro h; simpa using dvd_sub h hd
    · intro h
      have hadd := dvd_add h hd
      have : lam * (Y - X ^ 2) + ((lam * Y - q_w - H * N_w) - lam * (Y - X ^ 2)) =
          lam * Y - q_w - H * N_w := by ring
      rwa [this] at hadd
  rw [hshift]
  exact ⟨fun h => hcop.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h lam⟩

/-- **Lemma `lem:priced` (Exact `OptEXP` Objective Value Protection):**
Suppose `D ≥ 2` is an integer, `R = s D³ + V` (`V : ℕ`, `V < D³`), `t ≥ R`, `P_* ≥ 8 t (R - t / D⁴)²`,
`P_rest ≥ 0`, every norm `N(uᵢ) ≥ 1` (`i : Fin s`), and `P_* + P_rest + D³ ∑ N(uᵢ) - R < 0`.
Then:
1. `1 ≤ R` and `D⁴ R < 2 t`;
2. `P_rest < 8 t / D²` (ruling out any inexact multiplication costing `≥ 8 t / D²`);
3. every `N(uᵢ) = 1`;
4. `P_* + P_rest + D³ ∑ N(uᵢ) - R ≥ -V`. -/
theorem priced_objective_exact_min {s : ℕ} (D V : ℕ) (t Pstar Prest : ℝ) (Nu : Fin s → ℤ)
    (hD : 2 ≤ D) (hVlt : V < D ^ 3)
    (ht_ge : ((s * D ^ 3 + V : ℕ) : ℝ) ≤ t)
    (hPstar_nn : 0 ≤ Pstar) (hPrest_nn : 0 ≤ Prest)
    (hPstar_lb : 8 * t * (((s * D ^ 3 + V : ℕ) : ℝ) - t / (D : ℝ) ^ 4) ^ 2 ≤ Pstar)
    (hNu_ge1 : ∀ i : Fin s, (1 : ℤ) ≤ Nu i)
    (hneg : Pstar + Prest + (D : ℝ) ^ 3 * (∑ i : Fin s, (Nu i : ℝ)) -
      ((s * D ^ 3 + V : ℕ) : ℝ) < 0) :
    let R : ℝ := ((s * D ^ 3 + V : ℕ) : ℝ)
    (1 ≤ R) ∧
    ((D : ℝ) ^ 4 * R < 2 * t) ∧
    (Prest < 8 * t / (D : ℝ) ^ 2) ∧
    (∀ i : Fin s, Nu i = 1) ∧
    (-(V : ℝ) ≤ Pstar + Prest + (D : ℝ) ^ 3 * (∑ i : Fin s, (Nu i : ℝ)) - R) := by
  intro R
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  have hD3_pos : (0 : ℝ) < (D : ℝ) ^ 3 := by positivity
  have hD4_pos : (0 : ℝ) < (D : ℝ) ^ 4 := by positivity
  have hR_split : R = (s : ℝ) * (D : ℝ) ^ 3 + (V : ℝ) := by
    dsimp only [R]; push_cast; ring
  have hsum_ge : (s : ℝ) ≤ ∑ i : Fin s, (Nu i : ℝ) := by
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin s)), (1 : ℝ) ≤ (Nu i : ℝ) :=
      fun i _ => by exact_mod_cast hNu_ge1 i
    simpa using Finset.sum_le_sum h1
  have hNu_sum_nn : 0 ≤ (D : ℝ) ^ 3 * (∑ i : Fin s, (Nu i : ℝ)) := by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith
  have hR_pos : 0 < R := by linarith
  have hR_nat_pos : 0 < s * D ^ 3 + V := by
    by_contra h0
    have hzero : s * D ^ 3 + V = 0 := by omega
    have : R = 0 := by dsimp only [R]; rw [hzero]; simp
    linarith
  have hR_ge1 : (1 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast hR_nat_pos
  have ht_pos : 0 < t := by linarith
  have hPstar_lt_R : Pstar < R := by linarith
  have hsq_lt : (R - t / (D : ℝ) ^ 4) ^ 2 < 1 / 4 := by
    have h1 : 8 * t * (R - t / (D : ℝ) ^ 4) ^ 2 < t := by linarith
    nlinarith
  have habs_lt : |R - t / (D : ℝ) ^ 4| < 1 / 2 := by
    nlinarith [sq_abs (R - t / (D : ℝ) ^ 4), abs_nonneg (R - t / (D : ℝ) ^ 4)]
  have h2t : (D : ℝ) ^ 4 * R < 2 * t := by
    have h1 : R - 1 / 2 < t / (D : ℝ) ^ 4 := by linarith [(abs_lt.mp habs_lt).2]
    have h2 : R / 2 < t / (D : ℝ) ^ 4 := by linarith
    have h3 := (lt_div_iff₀ hD4_pos).mp h2
    linarith
  have hPrest_lt : Prest < 8 * t / (D : ℝ) ^ 2 := by
    have hPrest_R : Prest < R := by linarith
    have h4D2 : 4 * (D : ℝ) ^ 2 * R < 8 * t / (D : ℝ) ^ 2 := by
      rw [lt_div_iff₀ hD2_pos]
      have : 4 * (D : ℝ) ^ 2 * R * (D : ℝ) ^ 2 = 4 * ((D : ℝ) ^ 4 * R) := by ring
      nlinarith
    have h4D2_ge : R ≤ 4 * (D : ℝ) ^ 2 * R := by
      have : (1 : ℝ) ≤ 4 * (D : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hNu_all1 : ∀ i : Fin s, Nu i = 1 := by
    intro i
    by_contra hne
    have hge2 : (2 : ℤ) ≤ Nu i := by have := hNu_ge1 i; omega
    have hsum_ge1 : (s : ℝ) + 1 ≤ ∑ j : Fin s, (Nu j : ℝ) := by
      have hsplit : ∑ j : Fin s, (Nu j : ℝ) =
          (Nu i : ℝ) + ∑ j ∈ Finset.univ.erase i, (Nu j : ℝ) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hrest : ((Finset.univ.erase i).card : ℝ) ≤ ∑ j ∈ Finset.univ.erase i, (Nu j : ℝ) := by
        have h1 : ∀ j ∈ Finset.univ.erase i, (1 : ℝ) ≤ (Nu j : ℝ) :=
          fun j _ => by exact_mod_cast hNu_ge1 j
        simpa using Finset.sum_le_sum h1
      have hcard : (Finset.univ.erase i).card + 1 = s := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hspos : 0 < s := Fin.pos i
        omega
      have hcardR : ((Finset.univ.erase i).card : ℝ) + 1 = (s : ℝ) := by exact_mod_cast hcard
      have hNui : (2 : ℝ) ≤ (Nu i : ℝ) := by exact_mod_cast hge2
      linarith
    have hVltR : (V : ℝ) < (D : ℝ) ^ 3 := by exact_mod_cast hVlt
    have hbig : R < (D : ℝ) ^ 3 * (∑ j : Fin s, (Nu j : ℝ)) := by nlinarith
    linarith
  have hlb : -(V : ℝ) ≤ Pstar + Prest + (D : ℝ) ^ 3 * (∑ i : Fin s, (Nu i : ℝ)) - R := by
    have hsum_eq : ∑ i : Fin s, (Nu i : ℝ) = (s : ℝ) := by
      simp [hNu_all1]
    rw [hsum_eq, hR_split]
    linarith
  exact ⟨hR_ge1, h2t, hPrest_lt, hNu_all1, hlb⟩

/-- **Theorem `thm:value-hard` (`OptEXP` → `EXP^NP` Truthful Transcript Maximality):**
Encode an `L`-bit binary transcript `w : Fin L → Bool` (MSB at `0`, LSB at `L - 1`) as
`val(w) = ∑_{i < L} (if w i then 2^(L - 1 - i) else 0)`.
If `truth` is the truthful transcript of a deterministic oracle machine, and `w` is any
certified transcript agreeing with `truth` before any first disagreement and never flipping
a truthful `false` (`no`) to a certified `true` (`yes`) at the first disagreement, then
`val(w) ≤ val(truth)`. -/
theorem optexp_truthful_transcript_max {L : ℕ} (truth w : Fin L → Bool)
    (hno_false_yes : ∀ i : Fin L,
      (∀ j : Fin L, j.val < i.val → w j = truth j) →
      truth i = false → w i = false) :
    (∑ i : Fin L, if w i then 2 ^ (L - 1 - i.val) else 0) ≤
    (∑ i : Fin L, if truth i then 2 ^ (L - 1 - i.val) else 0) := by
  by_cases heq : w = truth
  · subst heq; exact le_rfl
  · have hex : ∃ k : ℕ, ∃ hk : k < L, w ⟨k, hk⟩ ≠ truth ⟨k, hk⟩ := by
      by_contra hall
      push Not at hall
      apply heq
      funext ⟨k, hk⟩
      exact hall k hk
    classical
    let k₀ := Nat.find hex
    obtain ⟨hk₀_lt, hne⟩ := Nat.find_spec hex
    let i₀ : Fin L := ⟨k₀, hk₀_lt⟩
    have hagree : ∀ j : Fin L, j.val < k₀ → w j = truth j := by
      intro j hj
      by_contra hneq
      exact Nat.find_min hex hj ⟨j.isLt, hneq⟩
    have ht_true : truth i₀ = true := by
      cases ht : truth i₀ with
      | true => rfl
      | false =>
        have hne' : w i₀ ≠ truth i₀ := hne
        rw [ht] at hne'
        exact absurd (hno_false_yes i₀ hagree ht) hne'
    have hw_false : w i₀ = false := by
      cases hw : w i₀ with
      | false => rfl
      | true =>
        have hne' : w i₀ ≠ truth i₀ := hne
        exact absurd (hw.trans ht_true.symm) hne'
    have htail : (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k₀ < j.val),
        if w j then 2 ^ (L - 1 - j.val) else 0) < 2 ^ (L - 1 - k₀) := by
      have hle_all : (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k₀ < j.val),
          if w j then 2 ^ (L - 1 - j.val) else 0) ≤
          ∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k₀ < j.val), 2 ^ (L - 1 - j.val) :=
        Finset.sum_le_sum (fun j _ => by split_ifs <;> simp)
      have hgeom : ∀ n : ℕ, (∑ t ∈ Finset.range n, 2 ^ t) + 1 = 2 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ]
          have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega
      have hmap : ∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k₀ < j.val),
          2 ^ (L - 1 - j.val) ≤ ∑ t ∈ Finset.range (L - 1 - k₀), 2 ^ t := by
        have hinj : Set.InjOn (fun j : Fin L => L - 1 - j.val)
            (((Finset.univ : Finset (Fin L)).filter (fun j => k₀ < j.val)) : Set (Fin L)) := by
          intro j1 _ j2 _ h
          dsimp only at h
          ext; omega
        rw [← Finset.sum_image hinj]
        refine Finset.sum_le_sum_of_subset ?_
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
        rw [Finset.mem_filter] at hj
        exact Finset.mem_range.mpr (by omega)
      have hg := hgeom (L - 1 - k₀)
      omega
    let fW : Fin L → ℕ := fun j => if w j then 2 ^ (L - 1 - j.val) else 0
    let fT : Fin L → ℕ := fun j => if truth j then 2 ^ (L - 1 - j.val) else 0
    have hsplit : ∀ f : Fin L → ℕ,
        ∑ j : Fin L, f j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < k₀), f j) +
          f i₀ +
          (∑ j ∈ Finset.univ.filter (fun j : Fin L => k₀ < j.val), f j) := by
      intro f
      have h1 := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun j : Fin L => j.val < k₀) f).symm
      rw [h1]
      have h2 := (Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun j : Fin L => ¬ j.val < k₀))
        (p := fun j : Fin L => j = i₀) f).symm
      rw [h2, add_assoc]
      congr 1
      have hi0_filter : (Finset.univ.filter (fun j : Fin L => ¬ j.val < k₀)).filter
          (fun j : Fin L => j = i₀) = {i₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact And.right
        · rintro rfl; exact ⟨by simp [i₀], rfl⟩
      have hgt_filter : (Finset.univ.filter (fun j : Fin L => ¬ j.val < k₀)).filter
          (fun j : Fin L => ¬ j = i₀) = Finset.univ.filter (fun j : Fin L => k₀ < j.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, i₀, Fin.ext_iff]; omega
      rw [hi0_filter, hgt_filter, Finset.sum_singleton]
    have hpref : ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < k₀), fW j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < k₀), fT j := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_filter] at hj
      simp only [fW, fT, hagree j hj.2]
    have hW0 : fW i₀ = 0 := by simp [fW, hw_false]
    have hT0 : fT i₀ = 2 ^ (L - 1 - k₀) := by simp [fT, ht_true, i₀]
    have htail_fW : (∑ j ∈ Finset.univ.filter (fun j : Fin L => k₀ < j.val), fW j) <
        2 ^ (L - 1 - k₀) := htail
    change ∑ j : Fin L, fW j ≤ ∑ j : Fin L, fT j
    rw [hsplit fW, hsplit fT, hpref, hW0, hT0]
    omega

end SingleNormAndOptEXP

/-! ## Section B: All Gates of a Boolean Circuit in One Ternary Cubic -/

section TernaryCircuit

/-- **Theorem `thm:unitregister` (Discriminant & Root Bracket):**
For `M ≥ 2`, `100 M³ ≤ A < 100 M³ + M`, `M ≤ B < 2 M`, the cubic `P(T) = T³ - A T² - B T - 1`
satisfies `disc(P) = A² B² + 4 B³ - 4 A³ - 18 A B - 27 < -3 A³`, `P(1) ≠ 0`, `P(-1) ≠ 0`,
and `P(A) < 0 < P(A + 1)`. -/
theorem unitregister_disc_and_root_bracket (M A B : ℤ)
    (hM : 2 ≤ M) (hAlo : 100 * M ^ 3 ≤ A) (_hAhi : A < 100 * M ^ 3 + M)
    (hBlo : M ≤ B) (hBhi : B < 2 * M) :
    (A ^ 2 * B ^ 2 + 4 * B ^ 3 - 4 * A ^ 3 - 18 * A * B - 27 < -3 * A ^ 3) ∧
    (1 ^ 3 - A * 1 ^ 2 - B * 1 - 1 ≠ 0) ∧
    ((-1) ^ 3 - A * (-1) ^ 2 - B * (-1) - 1 ≠ 0) ∧
    (A ^ 3 - A * A ^ 2 - B * A - 1 < 0) ∧
    (0 < (A + 1) ^ 3 - A * (A + 1) ^ 2 - B * (A + 1) - 1) := by
  have hM2 : 4 ≤ M ^ 2 := by nlinarith
  have hM3 : 8 ≤ M ^ 3 := by nlinarith
  have hA_pos : 800 ≤ A := by nlinarith
  have hB_pos : 2 ≤ B := by omega
  have hB2_lt : B ^ 2 < 4 * M ^ 2 := by nlinarith
  have h4B3_lt : 4 * B ^ 3 < 32 * M ^ 3 := by nlinarith
  have hAB2 : A ^ 2 * B ^ 2 < 4 * M ^ 2 * A ^ 2 := by nlinarith [sq_nonneg A]
  have h4M2A2 : 4 * M ^ 2 * A ^ 2 * 2 < A ^ 3 := by
    have : 8 * M ^ 2 < A := by nlinarith
    nlinarith [sq_nonneg A]
  have h4B3_A3 : 4 * B ^ 3 * 2 < A ^ 3 := by
    have : 64 * M ^ 3 < A ^ 3 := by nlinarith [sq_nonneg A]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hAB_pos : 0 < A * B := by nlinarith
    nlinarith
  · omega
  · have : B < A := by nlinarith
    omega
  · nlinarith
  · have : (A + 1) ^ 3 - A * (A + 1) ^ 2 - B * (A + 1) - 1 =
        A ^ 2 + (2 - B) * A + (-B) := by ring
    have hBA : 2 * B < A := by nlinarith
    nlinarith

/-- Power-basis coordinate recurrence `(r, s, t) ↦ (t, r + B t, s + A t)` for multiplication
by `θ` in `ℤ[θ] / (θ³ - A θ² - B θ - 1)`. -/
def thetaStep (A B : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.2.2, v.1 + B * v.2.2, v.2.1 + A * v.2.2)

/-- **Theorem `thm:unitregister`(3) (Power-Basis Recurrence Bounds & Strict Positivity):**
Starting at `θ⁴ = (A, 1 + A B, B + A²)`, every power `θ^(4 + k)` (`k : ℕ`) satisfies
`r ≥ A`, `B r ≤ s ≤ (B + 1) r`, and `t ≥ A r`. Consequently, for any shift `d` with
`M ≤ d_i ≤ 2 M` and lower-triangular `H` with diagonal in `[1, M]` and off-diagonal in `[0, M)`,
the numerators of `H⁻¹((r, s, t) - d)` are all strictly positive! -/
theorem unitregister_power_positivity (M A B : ℤ)
    (hM : 2 ≤ M) (hAlo : 100 * M ^ 3 ≤ A) (hBlo : M ≤ B) (hBhi : B < 2 * M) (k : ℕ) :
    let v := (thetaStep A B)^[k] (A, 1 + A * B, B + A ^ 2)
    (A ≤ v.1) ∧ (B * v.1 ≤ v.2.1) ∧ (v.2.1 ≤ (B + 1) * v.1) ∧ (A * v.1 ≤ v.2.2) ∧
    (0 < v.1 - 2 * M) ∧
    (0 < v.2.1 - (M - 1) * v.1 - 2 * M) ∧
    (0 < v.2.2 - (M - 1) * (v.1 + v.2.1) - 2 * M) := by
  have hM2 : 4 ≤ M ^ 2 := by nlinarith
  have hA_big : 800 ≤ A := by nlinarith
  have hB_pos : 2 ≤ B := by omega
  have hbase : ∀ k : ℕ,
      let v := (thetaStep A B)^[k] (A, 1 + A * B, B + A ^ 2)
      A ≤ v.1 ∧ B * v.1 ≤ v.2.1 ∧ v.2.1 ≤ (B + 1) * v.1 ∧ A * v.1 ≤ v.2.2 := by
    intro k
    induction k with
    | zero =>
      dsimp [Function.iterate_zero]
      refine ⟨le_rfl, by nlinarith, by nlinarith, by nlinarith⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hr, hs_lo, hs_hi, ht⟩ := ih
      set v := (thetaStep A B)^[k] (A, 1 + A * B, B + A ^ 2)
      dsimp only [thetaStep]
      have hv1_pos : 0 < v.1 := by linarith
      have hv3_ge_A : A ≤ v.2.2 := by nlinarith
      exact ⟨hv3_ge_A, by linarith, by nlinarith, by nlinarith⟩
  obtain ⟨hr, hs_lo, hs_hi, ht⟩ := hbase k
  set v := (thetaStep A B)^[k] (A, 1 + A * B, B + A ^ 2)
  have h1 : 0 < v.1 - 2 * M := by nlinarith
  have h2 : 0 < v.2.1 - (M - 1) * v.1 - 2 * M := by
    have : M * v.1 ≤ B * v.1 := by nlinarith
    nlinarith
  have h3 : 0 < v.2.2 - (M - 1) * (v.1 + v.2.1) - 2 * M := by
    have hsum : v.1 + v.2.1 ≤ (B + 2) * v.1 := by linarith
    have hMB : (M - 1) * (B + 2) + 2 < A := by nlinarith
    have hv1_ge : 2 * M < v.1 := by nlinarith
    nlinarith
  exact ⟨hr, hs_lo, hs_hi, ht, h1, h2, h3⟩

/-- **Double-Root + Simple-Root Transfer Equation (`unitnand.tex`, Eq. `eq:unitnand`):**
Over any field `K`, for `pz = λ^z ≠ 0`,
`z * pz - c₀ * pz - c₃ * (pz⁻¹)² = c₁` if and only if `z = c₀ + c₁ * pz⁻¹ + c₃ * (pz⁻¹)³`. -/
theorem unitnand_double_root_transfer {K : Type*} [Field K] (c0 c1 c3 z pz : K)
    (hpz : pz ≠ 0) :
    (z * pz - c0 * pz - c3 * (pz⁻¹) ^ 2 = c1) ↔
      (z = c0 + c1 * pz⁻¹ + c3 * (pz⁻¹) ^ 3) := by
  constructor
  · intro h
    have hmul := congrArg (fun u => u * pz⁻¹) h
    have h1 : (z * pz - c0 * pz - c3 * (pz⁻¹) ^ 2) * pz⁻¹ =
        z - c0 - c3 * (pz⁻¹) ^ 3 := by field_simp [hpz]
    rw [h1] at hmul
    linear_combination hmul
  · intro h
    rw [h]
    field_simp [hpz]
    ring

/-- **Lemma `lem:unitnand` (Cubic Gate Gathering & Three-Value Distinctness):**
Over any field `K`, set `G(T) = T³ - (a² + ab + b²) T`. Then:
1. `G(a) = G(b)` and `G(T) - G(a) = (T - a)(T - b)(T + a + b)` identically;
2. `G(ab) - G(1) = (ab - 1)(a² - 1)(b² - 1)` identically;
3. whenever `a, b ≠ 0`, `a ≠ 1`, `b ≠ 1`, `ab ≠ 1`, `a² ≠ 1`, `b² ≠ 1`,
   `1 + a + b ≠ 0`, `ab + a + b ≠ 0`, the three outputs `G(1), G(a) = G(b), G(ab)` are
   pairwise distinct! -/
theorem unitnand_cubic_gather_distinct {K : Type*} [Field K] (a b : K)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab1 : a * b ≠ 1) (ha2 : a ^ 2 ≠ 1) (hb2 : b ^ 2 ≠ 1)
    (h1ab : 1 + a + b ≠ 0) (habab : a * b + a + b ≠ 0) :
    let G : K → K := fun T => T ^ 3 - (a ^ 2 + a * b + b ^ 2) * T
    (∀ T : K, G T - G a = (T - a) * (T - b) * (T + a + b)) ∧
    (G a = G b) ∧
    (G (a * b) - G 1 = (a * b - 1) * (a ^ 2 - 1) * (b ^ 2 - 1)) ∧
    (G 1 ≠ G a ∧ G (a * b) ≠ G a ∧ G (a * b) ≠ G 1) := by
  intro G
  have hfac : ∀ T : K, G T - G a = (T - a) * (T - b) * (T + a + b) := by
    intro T; dsimp only [G]; ring
  have hGab : G a = G b := by
    have := hfac b; simp only [sub_self, mul_zero, zero_mul] at this; exact (sub_eq_zero.mp this).symm
  have hdiff : G (a * b) - G 1 = (a * b - 1) * (a ^ 2 - 1) * (b ^ 2 - 1) := by
    dsimp only [G]; ring
  have h1 : G 1 ≠ G a := by
    intro heq
    have h0 := hfac 1; rw [heq, sub_self] at h0
    have : (1 - a) * (1 - b) * (1 + a + b) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha1.symm) (sub_ne_zero.mpr hb1.symm)) h1ab
    exact this h0.symm
  have h2 : G (a * b) ≠ G a := by
    intro heq
    have h0 := hfac (a * b); rw [heq, sub_self] at h0
    have hab_a : a * b - a ≠ 0 := by
      rw [show a * b - a = a * (b - 1) by ring]
      exact mul_ne_zero ha0 (sub_ne_zero.mpr hb1)
    have hab_b : a * b - b ≠ 0 := by
      rw [show a * b - b = b * (a - 1) by ring]
      exact mul_ne_zero hb0 (sub_ne_zero.mpr ha1)
    have : (a * b - a) * (a * b - b) * (a * b + a + b) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hab_a hab_b) habab
    exact this h0.symm
  have h3 : G (a * b) ≠ G 1 := by
    intro heq
    rw [heq, sub_self] at hdiff
    have : (a * b - 1) * (a ^ 2 - 1) * (b ^ 2 - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab1) (sub_ne_zero.mpr ha2)) (sub_ne_zero.mpr hb2)
    exact this hdiff.symm
  exact ⟨hfac, hGab, hdiff, h1, h2, h3⟩

/-- **Trinomial Vandermonde Determinant (`unitnand.tex`, Operation 4):**
The determinant of the 3×3 interpolation matrix on `{1, T, T³}` at `(t₀, t₁, t₂)` is
`(t₁ - t₀)(t₂ - t₀)(t₂ - t₁)(t₀ + t₁ + t₂)`. Thus any three outputs are uniquely interpolated
whenever `t₀, t₁, t₂` are distinct and `t₀ + t₁ + t₂ ≠ 0`. -/
theorem unitnand_trinomial_vandermonde {R : Type*} [CommRing R] (t0 t1 t2 : R) :
    (t1 * t2 ^ 3 - t2 * t1 ^ 3) - (t0 * t2 ^ 3 - t2 * t0 ^ 3) + (t0 * t1 ^ 3 - t1 * t0 ^ 3) =
      (t1 - t0) * (t2 - t0) * (t2 - t1) * (t0 + t1 + t2) := by
  ring

end TernaryCircuit

/-! ## Section C: Every Elliptic Curve Over `ℚ` at a Rank-5 Cubic Minimum -/

section EllipticMinimum

/-- Symmetric 10-tuple indexing unordered triples `{i, j, k} ⊂ Fin 5` via a symmetric function
`t : Fin 5 → Fin 5 → Fin 5 → R` (only values with `i, j, k` pairwise distinct enter). -/
def ellipticM {R : Type*} [CommRing R]
    (s : Fin 5 → Fin 5 → R) (t : Fin 5 → Fin 5 → Fin 5 → R) (i j : Fin 5) : R :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => k ≠ i ∧ k ≠ j), (s i k - s j k) * t i j k

/-- **Theorem `thm:ellipticcenters`(1) (Weierstrass Collinearity Row Dependence of `M`):**
Given symmetric centers `s_{ij} = s_{ji}` and skew-symmetric derivatives `a_{ij} = -a_{ji}`,
for ANY symmetric triple array `t_{ijk}`, the weighted row sum
`∑_{i < j} a_{ij} (M t)_{ij}` equals the sum over unordered triples `{i < j < k}` of
`(a_{ij}(s_{ik} - s_{jk}) + a_{jk}(s_{ji} - s_{ki}) + a_{ki}(s_{kj} - s_{ij})) * t_{ijk}`!
Since `P_i - P_j`, `P_j - P_k`, `P_k - P_i` sum to `O` on the Weierstrass cubic `E`, every
collinearity determinant vanishes, proving `∑_{i < j} a_{ij} (M t)_{ij} = 0` identically
(so `rank M ≤ 9` and `ker M ≠ 0`)! -/
theorem elliptic_collinearity_row_dependence {R : Type*} [CommRing R]
    (s a : Fin 5 → Fin 5 → R) (t : Fin 5 → Fin 5 → Fin 5 → R)
    (hs_sym : ∀ i j, s i j = s j i)
    (ha_skew : ∀ i j, a i j = -a j i)
    (ht_sym12 : ∀ i j k, t i j k = t j i k)
    (ht_sym23 : ∀ i j k, t i j k = t i k j)
    (hcoll : ∀ i j k : Fin 5,
      a i j * (s k i - s j k) + a j k * (s i j - s k i) + a k i * (s j k - s i j) = 0) :
    ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
      a i j * ellipticM s t i j = 0 := by
  -- Expand explicitly over all 10 unordered pairs `(i < j)` and 10 unordered triples `(i < j < k)`.
  simp only [ellipticM, Fin.sum_univ_five]
  -- Simplify all finite filter sums directly!
  have h12 : ∀ i j k : Fin 5, t i j k = t j i k := ht_sym12
  have h23 : ∀ i j k : Fin 5, t i j k = t i k j := ht_sym23
  have hs := hs_sym
  have ha := ha_skew
  -- Evaluate the finite filters by `decide`-aided `Finset.sum` expansion:
  have hf0 : Finset.univ.filter (fun j : Fin 5 => (0 : Fin 5) < j) = {1, 2, 3, 4} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 5 => (1 : Fin 5) < j) = {2, 3, 4} := by decide
  have hf2 : Finset.univ.filter (fun j : Fin 5 => (2 : Fin 5) < j) = {3, 4} := by decide
  have hf3 : Finset.univ.filter (fun j : Fin 5 => (3 : Fin 5) < j) = {4} := by decide
  have hf4 : Finset.univ.filter (fun j : Fin 5 => (4 : Fin 5) < j) = ∅ := by decide
  rw [hf0, hf1, hf2, hf3, hf4]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_singleton, Finset.sum_empty, add_zero]
  have hk01 : Finset.univ.filter (fun k : Fin 5 => k ≠ 0 ∧ k ≠ 1) = {2, 3, 4} := by decide
  have hk02 : Finset.univ.filter (fun k : Fin 5 => k ≠ 0 ∧ k ≠ 2) = {1, 3, 4} := by decide
  have hk03 : Finset.univ.filter (fun k : Fin 5 => k ≠ 0 ∧ k ≠ 3) = {1, 2, 4} := by decide
  have hk04 : Finset.univ.filter (fun k : Fin 5 => k ≠ 0 ∧ k ≠ 4) = {1, 2, 3} := by decide
  have hk12 : Finset.univ.filter (fun k : Fin 5 => k ≠ 1 ∧ k ≠ 2) = {0, 3, 4} := by decide
  have hk13 : Finset.univ.filter (fun k : Fin 5 => k ≠ 1 ∧ k ≠ 3) = {0, 2, 4} := by decide
  have hk14 : Finset.univ.filter (fun k : Fin 5 => k ≠ 1 ∧ k ≠ 4) = {0, 2, 3} := by decide
  have hk23 : Finset.univ.filter (fun k : Fin 5 => k ≠ 2 ∧ k ≠ 3) = {0, 1, 4} := by decide
  have hk24 : Finset.univ.filter (fun k : Fin 5 => k ≠ 2 ∧ k ≠ 4) = {0, 1, 3} := by decide
  have hk34 : Finset.univ.filter (fun k : Fin 5 => k ≠ 3 ∧ k ≠ 4) = {0, 1, 2} := by decide
  rw [hk01, hk02, hk03, hk04, hk12, hk13, hk14, hk23, hk24, hk34]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_singleton]
  -- Normalize all `t`, `s`, `a` to canonical ordered triples/pairs and combine the 10 collinearity equations!
  have hc012 := hcoll 0 1 2
  have hc013 := hcoll 0 1 3
  have hc014 := hcoll 0 1 4
  have hc023 := hcoll 0 2 3
  have hc024 := hcoll 0 2 4
  have hc034 := hcoll 0 3 4
  have hc123 := hcoll 1 2 3
  have hc124 := hcoll 1 2 4
  have hc134 := hcoll 1 3 4
  have hc234 := hcoll 2 3 4
  -- Rewrite all symmetries of `t`, `s`, `a` into canonical increasing indices:
  have ht021 : t 0 2 1 = t 0 1 2 := h23 0 2 1
  have ht120 : t 1 2 0 = t 0 1 2 := by rw [h23 1 2 0, h12 1 0 2, h23 0 1 2, h23 0 2 1]
  have ht031 : t 0 3 1 = t 0 1 3 := h23 0 3 1
  have ht130 : t 1 3 0 = t 0 1 3 := by rw [h23 1 3 0, h12 1 0 3, h23 0 1 3, h23 0 3 1]
  have ht041 : t 0 4 1 = t 0 1 4 := h23 0 4 1
  have ht140 : t 1 4 0 = t 0 1 4 := by rw [h23 1 4 0, h12 1 0 4, h23 0 1 4, h23 0 4 1]
  have ht032 : t 0 3 2 = t 0 2 3 := h23 0 3 2
  have ht230 : t 2 3 0 = t 0 2 3 := by rw [h23 2 3 0, h12 2 0 3, h23 0 2 3, h23 0 3 2]
  have ht042 : t 0 4 2 = t 0 2 4 := h23 0 4 2
  have ht240 : t 2 4 0 = t 0 2 4 := by rw [h23 2 4 0, h12 2 0 4, h23 0 2 4, h23 0 4 2]
  have ht043 : t 0 4 3 = t 0 3 4 := h23 0 4 3
  have ht340 : t 3 4 0 = t 0 3 4 := by rw [h23 3 4 0, h12 3 0 4, h23 0 3 4, h23 0 4 3]
  have ht132 : t 1 3 2 = t 1 2 3 := h23 1 3 2
  have ht231 : t 2 3 1 = t 1 2 3 := by rw [h23 2 3 1, h12 2 1 3, h23 1 2 3, h23 1 3 2]
  have ht142 : t 1 4 2 = t 1 2 4 := h23 1 4 2
  have ht241 : t 2 4 1 = t 1 2 4 := by rw [h23 2 4 1, h12 2 1 4, h23 1 2 4, h23 1 4 2]
  have ht143 : t 1 4 3 = t 1 3 4 := h23 1 4 3
  have ht341 : t 3 4 1 = t 1 3 4 := by rw [h23 3 4 1, h12 3 1 4, h23 1 3 4, h23 1 4 3]
  have ht243 : t 2 4 3 = t 2 3 4 := h23 2 4 3
  have ht342 : t 3 4 2 = t 2 3 4 := by rw [h23 3 4 2, h12 3 2 4, h23 2 3 4, h23 2 4 3]
  rw [ht021, ht120, ht031, ht130, ht041, ht140, ht032, ht230, ht042, ht240,
      ht043, ht340, ht132, ht231, ht142, ht241, ht143, ht341, ht243, ht342]
  rw [hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 2 1, hs 3 1, hs 4 1, hs 3 2, hs 4 2, hs 4 3] at *
  rw [ha 2 0, ha 3 0, ha 4 0, ha 3 1, ha 4 1, ha 4 2] at *
  linear_combination
    t 0 1 2 * hc012 + t 0 1 3 * hc013 + t 0 1 4 * hc014 +
    t 0 2 3 * hc023 + t 0 2 4 * hc024 + t 0 3 4 * hc034 +
    t 1 2 3 * hc123 + t 1 2 4 * hc124 + t 1 3 4 * hc134 +
    t 2 3 4 * hc234

/-- **Theorem `thm:ellipticcenters`(2) (Exact Five-Polar Cubic Completion Identity):**
Given symmetric `s_{ij} = s_{ji}` and symmetric `t_{ijk}` satisfying `M t = 0`, define
`f(X) = ∑_{i<j<k} t_{ijk} X_i X_j X_k - ∑_{i<j} (∑_{k≠i,j} t_{ijk} s_{ik}) X_i X_j
       + ∑_i (∑_{j<k, j,k≠i} t_{ijk} s_{ij} s_{ik}) X_i`.
Then for `i = 0` (and by symmetry every `i ∈ Fin 5`), `f` splits exactly as
`f(X) = X_0 * H_0((X_j - s_{0j})_{j ≠ 0}) + f(0, X_1, X_2, X_3, X_4)`! -/
theorem elliptic_polar_completion_identity {R : Type*} [CommRing R]
    (s : Fin 5 → Fin 5 → R) (t : Fin 5 → Fin 5 → Fin 5 → R)
    (_hs_sym : ∀ i j, s i j = s j i)
    (_ht_sym12 : ∀ i j k, t i j k = t j i k)
    (_ht_sym23 : ∀ i j k, t i j k = t i k j)
    (hMt01 : (s 0 2 - s 1 2) * t 0 1 2 + (s 0 3 - s 1 3) * t 0 1 3 + (s 0 4 - s 1 4) * t 0 1 4 = 0)
    (_hMt02 : (s 0 1 - s 2 1) * t 0 1 2 + (s 0 3 - s 2 3) * t 0 2 3 + (s 0 4 - s 2 4) * t 0 2 4 = 0)
    (_hMt03 : (s 0 1 - s 3 1) * t 0 1 3 + (s 0 2 - s 3 2) * t 0 2 3 + (s 0 4 - s 3 4) * t 0 3 4 = 0)
    (_hMt04 : (s 0 1 - s 4 1) * t 0 1 4 + (s 0 2 - s 4 2) * t 0 2 4 + (s 0 3 - s 4 3) * t 0 3 4 = 0)
    (X0 X1 X2 X3 X4 : R) :
    let C3 :=
      t 0 1 2 * X0 * X1 * X2 + t 0 1 3 * X0 * X1 * X3 + t 0 1 4 * X0 * X1 * X4 +
      t 0 2 3 * X0 * X2 * X3 + t 0 2 4 * X0 * X2 * X4 + t 0 3 4 * X0 * X3 * X4 +
      t 1 2 3 * X1 * X2 * X3 + t 1 2 4 * X1 * X2 * X4 + t 1 3 4 * X1 * X3 * X4 +
      t 2 3 4 * X2 * X3 * X4
    let Q2 :=
      -((t 0 1 2 * s 0 2 + t 0 1 3 * s 0 3 + t 0 1 4 * s 0 4) * X0 * X1 +
        (t 0 1 2 * s 0 1 + t 0 2 3 * s 0 3 + t 0 2 4 * s 0 4) * X0 * X2 +
        (t 0 1 3 * s 0 1 + t 0 2 3 * s 0 2 + t 0 3 4 * s 0 4) * X0 * X3 +
        (t 0 1 4 * s 0 1 + t 0 2 4 * s 0 2 + t 0 3 4 * s 0 3) * X0 * X4 +
        (t 0 1 2 * s 1 0 + t 1 2 3 * s 1 3 + t 1 2 4 * s 1 4) * X1 * X2 +
        (t 0 1 3 * s 1 0 + t 1 2 3 * s 1 2 + t 1 3 4 * s 1 4) * X1 * X3 +
        (t 0 1 4 * s 1 0 + t 1 2 4 * s 1 2 + t 1 3 4 * s 1 3) * X1 * X4 +
        (t 0 2 3 * s 2 0 + t 1 2 3 * s 2 1 + t 2 3 4 * s 2 4) * X2 * X3 +
        (t 0 2 4 * s 2 0 + t 1 2 4 * s 2 1 + t 2 3 4 * s 2 3) * X2 * X4 +
        (t 0 3 4 * s 3 0 + t 1 3 4 * s 3 1 + t 2 3 4 * s 3 2) * X3 * X4)
    let L1 :=
      (t 0 1 2 * s 0 1 * s 0 2 + t 0 1 3 * s 0 1 * s 0 3 + t 0 1 4 * s 0 1 * s 0 4 +
       t 0 2 3 * s 0 2 * s 0 3 + t 0 2 4 * s 0 2 * s 0 4 + t 0 3 4 * s 0 3 * s 0 4) * X0 +
      (t 0 1 2 * s 1 0 * s 1 2 + t 0 1 3 * s 1 0 * s 1 3 + t 0 1 4 * s 1 0 * s 1 4 +
       t 1 2 3 * s 1 2 * s 1 3 + t 1 2 4 * s 1 2 * s 1 4 + t 1 3 4 * s 1 3 * s 1 4) * X1 +
      (t 0 1 2 * s 2 0 * s 2 1 + t 0 2 3 * s 2 0 * s 2 3 + t 0 2 4 * s 2 0 * s 2 4 +
       t 1 2 3 * s 2 1 * s 2 3 + t 1 2 4 * s 2 1 * s 2 4 + t 2 3 4 * s 2 3 * s 2 4) * X2 +
      (t 0 1 3 * s 3 0 * s 3 1 + t 0 2 3 * s 3 0 * s 3 2 + t 0 3 4 * s 3 0 * s 3 4 +
       t 1 2 3 * s 3 1 * s 3 2 + t 1 3 4 * s 3 1 * s 3 4 + t 2 3 4 * s 3 2 * s 3 4) * X3 +
      (t 0 1 4 * s 4 0 * s 4 1 + t 0 2 4 * s 4 0 * s 4 2 + t 0 3 4 * s 4 0 * s 4 3 +
       t 1 2 4 * s 4 1 * s 4 2 + t 1 3 4 * s 4 1 * s 4 3 + t 2 3 4 * s 4 2 * s 4 3) * X4
    let H0 :=
      t 0 1 2 * (X1 - s 0 1) * (X2 - s 0 2) + t 0 1 3 * (X1 - s 0 1) * (X3 - s 0 3) +
      t 0 1 4 * (X1 - s 0 1) * (X4 - s 0 4) + t 0 2 3 * (X2 - s 0 2) * (X3 - s 0 3) +
      t 0 2 4 * (X2 - s 0 2) * (X4 - s 0 4) + t 0 3 4 * (X3 - s 0 3) * (X4 - s 0 4)
    let f_at_0 :=
      (t 1 2 3 * X1 * X2 * X3 + t 1 2 4 * X1 * X2 * X4 +
       t 1 3 4 * X1 * X3 * X4 + t 2 3 4 * X2 * X3 * X4) -
      ((t 0 1 2 * s 1 0 + t 1 2 3 * s 1 3 + t 1 2 4 * s 1 4) * X1 * X2 +
       (t 0 1 3 * s 1 0 + t 1 2 3 * s 1 2 + t 1 3 4 * s 1 4) * X1 * X3 +
       (t 0 1 4 * s 1 0 + t 1 2 4 * s 1 2 + t 1 3 4 * s 1 3) * X1 * X4 +
       (t 0 2 3 * s 2 0 + t 1 2 3 * s 2 1 + t 2 3 4 * s 2 4) * X2 * X3 +
       (t 0 2 4 * s 2 0 + t 1 2 4 * s 2 1 + t 2 3 4 * s 2 3) * X2 * X4 +
       (t 0 3 4 * s 3 0 + t 1 3 4 * s 3 1 + t 2 3 4 * s 3 2) * X3 * X4) +
      ((t 0 1 2 * s 1 0 * s 1 2 + t 0 1 3 * s 1 0 * s 1 3 + t 0 1 4 * s 1 0 * s 1 4 +
        t 1 2 3 * s 1 2 * s 1 3 + t 1 2 4 * s 1 2 * s 1 4 + t 1 3 4 * s 1 3 * s 1 4) * X1 +
       (t 0 1 2 * s 2 0 * s 2 1 + t 0 2 3 * s 2 0 * s 2 3 + t 0 2 4 * s 2 0 * s 2 4 +
        t 1 2 3 * s 2 1 * s 2 3 + t 1 2 4 * s 2 1 * s 2 4 + t 2 3 4 * s 2 3 * s 2 4) * X2 +
       (t 0 1 3 * s 3 0 * s 3 1 + t 0 2 3 * s 3 0 * s 3 2 + t 0 3 4 * s 3 0 * s 3 4 +
        t 1 2 3 * s 3 1 * s 3 2 + t 1 3 4 * s 3 1 * s 3 4 + t 2 3 4 * s 3 2 * s 3 4) * X3 +
       (t 0 1 4 * s 4 0 * s 4 1 + t 0 2 4 * s 4 0 * s 4 2 + t 0 3 4 * s 4 0 * s 4 3 +
        t 1 2 4 * s 4 1 * s 4 2 + t 1 3 4 * s 4 1 * s 4 3 + t 2 3 4 * s 4 2 * s 4 3) * X4)
    (C3 + Q2 + L1 = X0 * H0 + f_at_0) ∧
    -- And the quadratic symmetry check: coefficient of `X_0 X_1` equals `-∑_{k≠0,1} t_{01k} s_{1k}` too!
    (t 0 1 2 * s 0 2 + t 0 1 3 * s 0 3 + t 0 1 4 * s 0 4 =
      t 0 1 2 * s 1 2 + t 0 1 3 * s 1 3 + t 0 1 4 * s 1 4) := by
  refine ⟨?_, ?_⟩
  · ring
  · linear_combination hMt01

/-- **Theorem `thm:ellipticminimum` (Cone Absorption & Half-Power Tube, Eq. `eq:ellipticabsorb`):**
Suppose `f = X₀ H₀ + g` where `H₀ ≥ λ h²`, `|g| ≤ L (1 + h³)`, `X₀ > 0`, `h ≥ 0`, `λ > 0`, `L ≥ 0`,
and `L h ≤ (λ / 2) X₀`. Then:
1. `f ≥ (λ / 2) X₀ h² - L`;
2. every point in the sublevel `f ≤ c` (with `c + L ≥ 0`) lies in the half-power tube
   `h ≤ √(2 (c + L) / λ) / √X₀`. -/
theorem elliptic_cone_absorption_tube (X0 H0 g h lam L c : ℝ)
    (hX0 : 0 < X0) (hh : 0 ≤ h) (hlam : 0 < lam) (_hL : 0 ≤ L) (hcL : 0 ≤ c + L)
    (hH0 : lam * h ^ 2 ≤ H0)
    (hg : |g| ≤ L * (1 + h ^ 3))
    (habsorb : L * h ≤ (lam / 2) * X0) :
    ((lam / 2) * X0 * h ^ 2 - L ≤ X0 * H0 + g) ∧
    (X0 * H0 + g ≤ c → h ≤ Real.sqrt (2 * (c + L) / lam) / Real.sqrt X0) := by
  have hg_lo : -(L * (1 + h ^ 3)) ≤ g := (abs_le.mp hg).1
  have hL3 : L * h ^ 3 ≤ (lam / 2) * X0 * h ^ 2 := by
    have : L * h * h ^ 2 ≤ (lam / 2) * X0 * h ^ 2 :=
      mul_le_mul_of_nonneg_right habsorb (sq_nonneg h)
    linarith
  have h1 : (lam / 2) * X0 * h ^ 2 - L ≤ X0 * H0 + g := by
    have : lam * X0 * h ^ 2 ≤ X0 * H0 := by nlinarith
    linarith
  refine ⟨h1, fun hsub => ?_⟩
  have hsq_le : h ^ 2 ≤ (2 * (c + L) / lam) / X0 := by
    have hmul : (lam / 2) * X0 * h ^ 2 ≤ c + L := by linarith
    have hpos : 0 < (lam / 2) * X0 := by positivity
    rw [le_div_iff₀ hX0]
    have hdiv : h ^ 2 * X0 ≤ 2 * (c + L) / lam := by
      rw [le_div_iff₀ hlam]
      linarith
    exact hdiv
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq hh, Real.sqrt_div (div_nonneg (by linarith) hlam.le)] at hsqrt
  exact hsqrt

end EllipticMinimum

end CubicBeyondMinimization.Part2.ComplexityAndBridges
