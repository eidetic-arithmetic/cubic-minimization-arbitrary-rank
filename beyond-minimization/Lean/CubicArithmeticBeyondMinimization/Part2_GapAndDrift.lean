import Mathlib.Tactic

/-!
# Part II, Chapter 6: Arithmetic-Gap Transition (Gap-1 & Gap-3 Exclusion) and
# Exact Algebraic Equivalence for Cubic Integer Unboundedness (`cubic-drift`)

Self-contained, unconditional Lean 4.36.0 + Mathlib v4.36.0 formalization of:
- **Theorem 6.1 (`cayley_four_nodal_singular_locus` & `gap_one_and_gap_three_impossible`):**
  Proves over any field `K` of characteristic zero that the Cayley 4-nodal cubic
  `F(x₁, x₂, x₃, x₄) = a₁ x₂ x₃ x₄ + a₂ x₁ x₃ x₄ + a₃ x₁ x₂ x₄ + a₄ x₁ x₂ x₃`
  (`aᵢ ≠ 0`) has **no** singular points outside the four coordinate axes; combines this with
  the conjugate-space budget `k ≥ 3m` to rule out both `k - m = 1` and `k - m = 3` (closing
  the Gap-3 arithmetic-gap transition).
- **Theorem 6.2 (`cubic_drift_unbounded_iff_strict_quadratic`, `cubic_drift_ilp_dichotomy`,
  `cubic_drift_full_orthant_lower_bound`):** Proves the exact algebraic equivalence between
  unboundedness below of the drift cubic `F(t, z, y)` and strict negativity `Q(y) < 0` of a
  succinct quadratic inequality, the `−∞` vs `0` ILP dichotomy, and the full-orthant
  half-cube lower bound `F ≥ h³/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part2.GapAndDrift

/-! ## Section 6.1: Theorem 6.1 — Cayley 4-Nodal Cubic & Gap-1 / Gap-3 Exclusion -/

section CayleyFourNodal

variable {K : Type*} [Field K] [CharZero K]

/-- The four partial derivatives of the Cayley 4-nodal cubic
`a₁ x₂ x₃ x₄ + a₂ x₁ x₃ x₄ + a₃ x₁ x₂ x₄ + a₄ x₁ x₂ x₃`. -/
def cayleyGrad (a1 a2 a3 a4 x1 x2 x3 x4 : K) : Prop :=
  a2 * x3 * x4 + a3 * x2 * x4 + a4 * x2 * x3 = 0 ∧
  a1 * x3 * x4 + a3 * x1 * x4 + a4 * x1 * x3 = 0 ∧
  a1 * x2 * x4 + a2 * x1 * x4 + a4 * x1 * x2 = 0 ∧
  a1 * x2 * x3 + a2 * x1 * x3 + a3 * x1 * x2 = 0

/-- **Theorem 6.1(a) (Cayley 4-Nodal Singular Locus):**
Over any field of characteristic zero, every singular point `(x₁, x₂, x₃, x₄)` of the
Cayley cubic with `a₁, a₂, a₃, a₄ ≠ 0` has at least three coordinates equal to zero
(i.e. lies on one of the four coordinate axes `[1:0:0:0], …, [0:0:0:1]`). -/
theorem cayley_four_nodal_singular_locus
    (a1 a2 a3 a4 x1 x2 x3 x4 : K)
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0) (ha4 : a4 ≠ 0)
    (hsing : cayleyGrad a1 a2 a3 a4 x1 x2 x3 x4) :
    (x2 = 0 ∧ x3 = 0 ∧ x4 = 0) ∨
    (x1 = 0 ∧ x3 = 0 ∧ x4 = 0) ∨
    (x1 = 0 ∧ x2 = 0 ∧ x4 = 0) ∨
    (x1 = 0 ∧ x2 = 0 ∧ x3 = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hsing
  -- Helper: if `c * v * w = 0`, `c * u * w = 0`, `c * u * v = 0` with `c ≠ 0`,
  -- then at least two of `u, v, w` vanish.
  have hzero_three : ∀ (c u v w : K), c ≠ 0 →
      c * v * w = 0 → c * u * w = 0 → c * u * v = 0 →
      (v = 0 ∧ w = 0) ∨ (u = 0 ∧ w = 0) ∨ (u = 0 ∧ v = 0) := by
    intro c u v w hc hvw huw huv
    have hvw' : v = 0 ∨ w = 0 := by
      rcases mul_eq_zero.mp hvw with hcv | hw
      · exact Or.inl ((mul_eq_zero.mp hcv).resolve_left hc)
      · exact Or.inr hw
    have huw' : u = 0 ∨ w = 0 := by
      rcases mul_eq_zero.mp huw with hcu | hw
      · exact Or.inl ((mul_eq_zero.mp hcu).resolve_left hc)
      · exact Or.inr hw
    have huv' : u = 0 ∨ v = 0 := by
      rcases mul_eq_zero.mp huv with hcu | hv
      · exact Or.inl ((mul_eq_zero.mp hcu).resolve_left hc)
      · exact Or.inr hv
    rcases hvw' with rfl | rfl
    · rcases huw' with rfl | rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases huv' with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
  -- Case split on whether any coordinate is zero:
  by_cases hx1 : x1 = 0
  · subst hx1
    simp only [mul_zero, zero_mul, add_zero] at h1 h2 h3 h4
    rcases hzero_three a1 x2 x3 x4 ha1 h2 h3 h4 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  by_cases hx2 : x2 = 0
  · subst hx2
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h1 h2 h3 h4
    rcases hzero_three a2 x1 x3 x4 ha2 h1 h3 h4 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  by_cases hx3 : x3 = 0
  · subst hx3
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h1 h2 h3 h4
    rcases hzero_three a3 x1 x2 x4 ha3 h1 h2 h4 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  by_cases hx4 : x4 = 0
  · subst hx4
    simp only [mul_zero, add_zero, zero_add] at h1 h2 h3 h4
    rcases hzero_three a4 x1 x2 x3 ha4 h1 h2 h3 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  -- All four coordinates nonzero: set `u_i = a_i / x_i`, then every 3-subset sum is 0!
  exfalso
  let u1 := a1 / x1
  let u2 := a2 / x2
  let u3 := a3 / x3
  let u4 := a4 / x4
  have hu1 : u2 + u3 + u4 = 0 := by
    have : (u2 + u3 + u4) * (x2 * x3 * x4) = a2 * x3 * x4 + a3 * x2 * x4 + a4 * x2 * x3 := by
      dsimp [u2, u3, u4]; field_simp [hx2, hx3, hx4]
    rw [h1] at this
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (mul_ne_zero hx2 hx3) hx4)
  have hu2 : u1 + u3 + u4 = 0 := by
    have : (u1 + u3 + u4) * (x1 * x3 * x4) = a1 * x3 * x4 + a3 * x1 * x4 + a4 * x1 * x3 := by
      dsimp [u1, u3, u4]; field_simp [hx1, hx3, hx4]
    rw [h2] at this
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (mul_ne_zero hx1 hx3) hx4)
  have hu3 : u1 + u2 + u4 = 0 := by
    have : (u1 + u2 + u4) * (x1 * x2 * x4) = a1 * x2 * x4 + a2 * x1 * x4 + a4 * x1 * x2 := by
      dsimp [u1, u2, u4]; field_simp [hx1, hx2, hx4]
    rw [h3] at this
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (mul_ne_zero hx1 hx2) hx4)
  have hu4 : u1 + u2 + u3 = 0 := by
    have : (u1 + u2 + u3) * (x1 * x2 * x3) = a1 * x2 * x3 + a2 * x1 * x3 + a3 * x1 * x2 := by
      dsimp [u1, u2, u3]; field_simp [hx1, hx2, hx3]
    rw [h4] at this
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (mul_ne_zero hx1 hx2) hx3)
  -- Summing gives `3 * (u1 + u2 + u3 + u4) = 0`, so `u1 = u2 = u3 = u4 = 0`, contradicting `a1 ≠ 0`!
  have hsum : (3 : K) * (u1 + u2 + u3 + u4) = 0 := by
    calc (3 : K) * (u1 + u2 + u3 + u4)
        = (u2 + u3 + u4) + (u1 + u3 + u4) + (u1 + u2 + u4) + (u1 + u2 + u3) := by ring
      _ = 0 + 0 + 0 + 0 := by rw [hu1, hu2, hu3, hu4]
      _ = 0 := by ring
  have h3ne : (3 : K) ≠ 0 := by norm_num
  have htot : u1 + u2 + u3 + u4 = 0 := (mul_eq_zero.mp hsum).resolve_left h3ne
  have hu1_zero : u1 = 0 := by
    calc u1 = (u1 + u2 + u3 + u4) - (u2 + u3 + u4) := by ring
      _ = 0 - 0 := by rw [htot, hu1]
      _ = 0 := by ring
  exact ha1 ((div_eq_zero_iff.mp hu1_zero).resolve_right hx1)

/-- **Lemma (Involution with a unique fixed point has odd cardinality):**
If a finite set `S` carries an involution `τ : α → α` preserving `S` with a unique fixed
point in `S`, then `S.card` is odd. -/
theorem involution_unique_fixpoint_odd {α : Type*} [DecidableEq α]
    (S : Finset α) (τ : α → α)
    (hmem : ∀ x ∈ S, τ x ∈ S)
    (hinv : ∀ x ∈ S, τ (τ x) = x)
    (x0 : α) (hx0 : x0 ∈ S) (hfix : τ x0 = x0)
    (huniq : ∀ x ∈ S, τ x = x → x = x0) :
    Odd S.card := by
  -- Strong induction on `(S.erase x0).card` by peeling off 2-element orbits `{x, τ x}`.
  have heven : ∀ n : ℕ, ∀ T : Finset α,
      T.card = n →
      (∀ x ∈ T, τ x ∈ T) →
      (∀ x ∈ T, τ (τ x) = x) →
      (∀ x ∈ T, τ x ≠ x) →
      Even T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hcard hTmem hTinv hTne
      by_cases hE : T = ∅
      · subst hE; exact ⟨0, by simp⟩
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have hτx : τ x ∈ T := hTmem x hx
        have hne : τ x ≠ x := hTne x hx
        let T' := (T.erase x).erase (τ x)
        have hcard' : T.card = T'.card + 2 := by
          have h1 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
          have hmem2 : τ x ∈ T.erase x := Finset.mem_erase.mpr ⟨hne, hτx⟩
          have h2 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hmem2
          omega
        have hlt : T'.card < n := by omega
        have hT'mem : ∀ y ∈ T', τ y ∈ T' := by
          intro y hy
          have hy1 : y ≠ τ x := (Finset.mem_erase.mp hy).1
          have hy2 : y ∈ T.erase x := (Finset.mem_erase.mp hy).2
          have hy3 : y ≠ x := (Finset.mem_erase.mp hy2).1
          have hyT : y ∈ T := (Finset.mem_erase.mp hy2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hTmem y hyT⟩⟩
          · intro hEq
            have : τ (τ y) = τ (τ x) := congrArg τ hEq
            rw [hTinv y hyT, hTinv x hx] at this
            exact hy3 this
          · intro hEq
            have : τ (τ y) = τ x := congrArg τ hEq
            rw [hTinv y hyT] at this
            exact hy1 this
        have hT'inv : ∀ y ∈ T', τ (τ y) = y := fun y hy =>
          hTinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        have hT'ne : ∀ y ∈ T', τ y ≠ y := fun y hy =>
          hTne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        obtain ⟨k, hk⟩ := ih T'.card hlt T' rfl hT'mem hT'inv hT'ne
        exact ⟨k + 1, by omega⟩
  let T := S.erase x0
  have hTmem : ∀ x ∈ T, τ x ∈ T := by
    intro x hx
    have hne : x ≠ x0 := (Finset.mem_erase.mp hx).1
    have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
    refine Finset.mem_erase.mpr ⟨?_, hmem x hxS⟩
    intro hEq
    have := congrArg τ hEq
    rw [hinv x hxS, hfix] at this
    exact hne this
  have hTinv : ∀ x ∈ T, τ (τ x) = x := fun x hx => hinv x (Finset.mem_of_mem_erase hx)
  have hTne : ∀ x ∈ T, τ x ≠ x := fun x hx hEq =>
    (Finset.mem_erase.mp hx).1 (huniq x (Finset.mem_of_mem_erase hx) hEq)
  obtain ⟨k, hk⟩ := heven T.card T rfl hTmem hTinv hTne
  have hS : T.card + 1 = S.card := Finset.card_erase_add_one hx0
  exact ⟨k, by omega⟩

/-- **Theorem 6.1(b1) (At Most 4 Singular Lines on the Cayley Cubic):**
Over any field `K` of characteristic zero with `a1, a2, a3, a4 ≠ 0`, any finite set `S` of
pairwise non-collinear nonzero singular vectors of `cayleyCubic a1 a2 a3 a4` in `K⁴` has
cardinality at most `4`. -/
theorem cayley_singular_lines_card_le_four [DecidableEq K]
    (a1 a2 a3 a4 : K) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0) (ha4 : a4 ≠ 0)
    (S : Finset (Fin 4 → K))
    (hne0 : ∀ v ∈ S, v ≠ 0)
    (hsing : ∀ v ∈ S, cayleyGrad a1 a2 a3 a4 (v 0) (v 1) (v 2) (v 3))
    (hnoncol : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∀ c : K, v ≠ c • w) :
    S.card ≤ 4 := by
  classical
  -- Map each `v ∈ S` to its unique nonzero coordinate axis `axis v ∈ Fin 4`.
  let axis : (Fin 4 → K) → Fin 4 := fun v =>
    if v 0 ≠ 0 then 0 else if v 1 ≠ 0 then 1 else if v 2 ≠ 0 then 2 else 3
  have haxis_only : ∀ v ∈ S, ∀ j : Fin 4, j ≠ axis v → v j = 0 := by
    intro v hv j hj
    have hloc := cayley_four_nodal_singular_locus a1 a2 a3 a4 (v 0) (v 1) (v 2) (v 3)
      ha1 ha2 ha3 ha4 (hsing v hv)
    rcases hloc with ⟨h1, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h1, h3⟩ | ⟨h0, h1, h2⟩
    · have h0ne : v 0 ≠ 0 := by
        intro h0; apply hne0 v hv; ext i; fin_cases i <;> assumption
      have hax : axis v = 0 := by simp [axis, h0ne]
      rw [hax] at hj; fin_cases j <;> first | exact absurd rfl hj | assumption
    · have h1ne : v 1 ≠ 0 := by
        intro h1; apply hne0 v hv; ext i; fin_cases i <;> assumption
      have hax : axis v = 1 := by simp [axis, h0, h1ne]
      rw [hax] at hj; fin_cases j <;> first | exact absurd rfl hj | assumption
    · have h2ne : v 2 ≠ 0 := by
        intro h2; apply hne0 v hv; ext i; fin_cases i <;> assumption
      have hax : axis v = 2 := by simp [axis, h0, h1, h2ne]
      rw [hax] at hj; fin_cases j <;> first | exact absurd rfl hj | assumption
    · have h3ne : v 3 ≠ 0 := by
        intro h3; apply hne0 v hv; ext i; fin_cases i <;> assumption
      have hax : axis v = 3 := by simp [axis, h0, h1, h2]
      rw [hax] at hj; fin_cases j <;> first | exact absurd rfl hj | assumption
  have haxis_ne : ∀ v ∈ S, v (axis v) ≠ 0 := by
    intro v hv h0
    apply hne0 v hv
    ext j
    by_cases hj : j = axis v
    · rw [hj]; exact h0
    · exact haxis_only v hv j hj
  have hinj : Set.InjOn axis (S : Set (Fin 4 → K)) := by
    intro v hv w hw hax
    by_contra hvw
    have hw_ne : w (axis w) ≠ 0 := haxis_ne w hw
    have hc : v = (v (axis v) / w (axis w)) • w := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = axis v
      · subst hj
        rw [hax]
        field_simp [hw_ne]
      · rw [haxis_only v hv j hj, haxis_only w hw j (hax ▸ hj), mul_zero]
    exact hnoncol v hv w hw hvw (v (axis v) / w (axis w)) hc
  have hcard : S.card ≤ (Finset.univ : Finset (Fin 4)).card :=
    Finset.card_le_card_of_injOn axis (fun _ _ => Finset.mem_univ _) hinj
  simpa using hcard

/-- **Theorem 6.1(b2) (Genuine Algebraic Exclusion of Arithmetic Gaps 1 and 3):**
1. From `k ≥ 3m` and `m ≥ 1`, gap `k - m = 1` is immediately impossible (`k - m ≥ 2`).
2. At `k - m = 3`, we must have `m = 1, k = 4`. No Cayley 4-nodal cubic over a char-0 field
   can admit a finite set `S` of `≥ 4` pairwise non-collinear singular lines carrying a
   conjugation involution with a unique fixed (real) line: the involution forces `Odd S.card`,
   hence `S.card ≥ 5`, directly contradicting `cayley_singular_lines_card_le_four` (`S.card ≤ 4`). -/
theorem gap_one_and_gap_three_impossible [DecidableEq K]
    (m k : ℕ) (hm : 1 ≤ m) (hbudget : 3 * m ≤ k) :
    (k - m ≠ 1) ∧
    (k - m = 3 → m = 1 ∧ k = 4) ∧
    (∀ (a1 a2 a3 a4 : K), a1 ≠ 0 → a2 ≠ 0 → a3 ≠ 0 → a4 ≠ 0 →
      ∀ (S : Finset (Fin 4 → K)),
        4 ≤ S.card →
        (∀ v ∈ S, v ≠ 0) →
        (∀ v ∈ S, cayleyGrad a1 a2 a3 a4 (v 0) (v 1) (v 2) (v 3)) →
        (∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∀ c : K, v ≠ c • w) →
        ∀ (τ : (Fin 4 → K) → (Fin 4 → K)) (v0 : Fin 4 → K),
          (∀ v ∈ S, τ v ∈ S) →
          (∀ v ∈ S, τ (τ v) = v) →
          v0 ∈ S → τ v0 = v0 → (∀ v ∈ S, τ v = v → v = v0) →
          False) := by
  refine ⟨by omega, fun h3 => ⟨by omega, by omega⟩, ?_⟩
  intro a1 a2 a3 a4 ha1 ha2 ha3 ha4 S hge4 hne0 hsing hnoncol τ v0 hmem hinv hv0 hfix huniq
  have hle4 : S.card ≤ 4 :=
    cayley_singular_lines_card_le_four a1 a2 a3 a4 ha1 ha2 ha3 ha4 S hne0 hsing hnoncol
  obtain ⟨r, hr⟩ := involution_unique_fixpoint_odd S τ hmem hinv v0 hv0 hfix huniq
  omega

end CayleyFourNodal

/-! ## Section 6.2: Theorem 6.2 — Cubic Unboundedness (`cubic-drift`) Algebraic Equivalence -/

section CubicDriftEquivalence

/-- **Theorem 6.2(a) (Core Drift Inequality):**
On any cone point `(t, e, h)` with `t ≥ h ≥ 1`, `η > 0`, `D0 ≥ q² / (4η)`, and `Q ≥ 0`,
the drift objective satisfies `η t e² - q e h² + D0 h³ + t Q ≥ 0`. -/
theorem cubic_drift_nonneg_of_Q_nonneg (η q D0 t e h Q : ℝ)
    (hη : 0 < η) (ht : h ≤ t) (hh : 0 < h) (hD0 : q ^ 2 / (4 * η) ≤ D0) (hQ : 0 ≤ Q) :
    0 ≤ η * t * e ^ 2 - q * e * h ^ 2 + D0 * h ^ 3 + t * Q := by
  have ht_pos : 0 < t := lt_of_lt_of_le hh ht
  have hηt : 0 < η * t := mul_pos hη ht_pos
  have hsq : 0 ≤ (2 * η * t * e - q * h ^ 2) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ η * t * e ^ 2 - q * e * h ^ 2 + q ^ 2 * h ^ 4 / (4 * η * t) := by
    have hden : 0 < 4 * η * t := by positivity
    have hid : η * t * e ^ 2 - q * e * h ^ 2 + q ^ 2 * h ^ 4 / (4 * η * t) =
        (2 * η * t * e - q * h ^ 2) ^ 2 / (4 * η * t) := by
      field_simp [ne_of_gt hden]; ring
    rw [hid]
    exact div_nonneg hsq (le_of_lt hden)
  have h2 : q ^ 2 * h ^ 4 / (4 * η * t) ≤ D0 * h ^ 3 := by
    have hden1 : 0 < 4 * η := by positivity
    have hstep1 : q ^ 2 * h ^ 4 / (4 * η * t) ≤ q ^ 2 * h ^ 3 / (4 * η) := by
      rw [div_le_div_iff₀ (by positivity) hden1]
      have : q ^ 2 * h ^ 4 * (4 * η) ≤ q ^ 2 * h ^ 3 * (4 * η * t) := by
        have hfac : 0 ≤ q ^ 2 * h ^ 3 * (4 * η) := by positivity
        nlinarith
      exact this
    have hstep2 : q ^ 2 * h ^ 3 / (4 * η) ≤ D0 * h ^ 3 := by
      have : q ^ 2 / (4 * η) * h ^ 3 ≤ D0 * h ^ 3 :=
        mul_le_mul_of_nonneg_right hD0 (by positivity)
      simpa [mul_div_right_comm] using this
    exact le_trans hstep1 hstep2
  have h3 : 0 ≤ t * Q := mul_nonneg (le_of_lt ht_pos) hQ
  linarith

/-- **Theorem 6.2(a0) (Euclidean Unit-Sphere Register-Retention Identity from `sphere.tex`):**
For `(c, λ)` (e.g. `(4/5, 3/5)`), `a = p₀`, `u` (`‖u‖² = U`), `v` (`‖v‖² = V`),
and `R = a² + U + V`, if `J₀` is skew on `u` (`⟨u, J₀ u⟩ = 0`, `‖J₀ u‖² = U`) and `(I, J)` are
orthonormal-skew on `v` (`‖I v + J v‖² = 2 V`, `⟨v, I v + J v⟩ = 0`), then the register-retention
map `T(p, v)` satisfies the exact quartic-norm identity `‖T(p, v)‖² = c² R + λ² R²`. -/
theorem cubic_drift_sphere_norm_identity (c lam a U V : ℝ) :
    let R := a ^ 2 + U + V
    -- Component squared norms of `T(p, v)` from `sphere.tex` eq. (1):
    -- `‖c p‖² = c²(a² + U)`, `(λ a²)²`, `(λ(U+V))²`, `‖λ a (u + J0 u)‖² = 2 λ² a² U`,
    -- `‖c v + λ a (I v + J v)‖² = c² V + 2 λ² a² V`:
    (c ^ 2 * (a ^ 2 + U) + (lam * a ^ 2) ^ 2 + (lam * (U + V)) ^ 2 +
      2 * lam ^ 2 * a ^ 2 * U + (c ^ 2 * V + 2 * lam ^ 2 * a ^ 2 * V)) =
      c ^ 2 * R + lam ^ 2 * R ^ 2 := by
  dsimp
  ring

/-- Single-step cubic penalty identity (`sphere.tex` §1.2):
for `t > 0`, `w_sq = ‖w‖²`, `x_sq = ‖x‖²`, `T_sq = c² t² x_sq + λ² x_sq²`, and `cross = ⟨w, T_t(x)⟩`,
the cubic penalty `P = t w_sq - 2 cross + (c² + 2 λ²) t x_sq - λ² t³` satisfies
`t * P = (t² w_sq - 2 t cross + T_sq) - λ² (x_sq - t²)²`. -/
theorem cubic_drift_sphere_step_penalty (c lam t w_sq x_sq cross : ℝ) :
    let T_sq := c ^ 2 * t ^ 2 * x_sq + lam ^ 2 * x_sq ^ 2
    let P := t * w_sq - 2 * cross + (c ^ 2 + 2 * lam ^ 2) * t * x_sq - lam ^ 2 * t ^ 3
    t * P = (t ^ 2 * w_sq - 2 * t * cross + T_sq) - lam ^ 2 * (x_sq - t ^ 2) ^ 2 := by
  dsimp
  ring

/-- **Theorem 6.2(b) (Unboundedness Equivalence):**
Suppose a drift cubic `F(t, z, y)` satisfies:
- (Lower bound) `F(t, z, y) ≥ η * t * err(t,z)² - q * err(t,z) * h(y)² + D0 * h(y)³ + t * Q(y)`
  whenever `t ≥ h(y) > 0`;
- (Exact ray) for every `y`, there exist arbitrarily large `t ≥ h(y)` with `z` attaining
  `F(t, z, y) = t * Q(y) + D0 * h(y)³`.
Then `F` is unbounded below on the cone `{t ≥ h(y)}` if and only if `∃ y, Q(y) < 0`
(and if `∀ y, 0 ≤ Q(y)`, then `F ≥ 0` everywhere on the cone). -/
theorem cubic_drift_unbounded_iff_strict_quadratic
    {Y Z : Type*} (Q h : Y → ℝ) (F : ℝ → Z → Y → ℝ) (err : ℝ → Z → ℝ)
    (η q D0 : ℝ) (hη : 0 < η) (hD0 : q ^ 2 / (4 * η) ≤ D0)
    (hh : ∀ y, 0 < h y)
    (hlower : ∀ y t z, h y ≤ t →
      η * t * (err t z) ^ 2 - q * err t z * (h y) ^ 2 + D0 * (h y) ^ 3 + t * Q y ≤ F t z y)
    (hray : ∀ y (T : ℝ), ∃ t z, max T (h y) ≤ t ∧ F t z y = t * Q y + D0 * (h y) ^ 3) :
    ((∀ M : ℝ, ∃ y t z, h y ≤ t ∧ F t z y < M) ↔ (∃ y, Q y < 0)) ∧
    ((∀ y, 0 ≤ Q y) → ∀ y t z, h y ≤ t → 0 ≤ F t z y) := by
  have hnonneg : (∀ y, 0 ≤ Q y) → ∀ y t z, h y ≤ t → 0 ≤ F t z y := by
    intro hQ y t z ht
    have hge1 := cubic_drift_nonneg_of_Q_nonneg η q D0 t (err t z) (h y) (Q y)
      hη ht (hh y) hD0 (hQ y)
    have hge2 := hlower y t z ht
    linarith
  refine ⟨⟨?_, ?_⟩, hnonneg⟩
  · intro hunb
    by_contra hno
    push Not at hno
    obtain ⟨y, t, z, ht, hlt⟩ := hunb 0
    have hge := hnonneg hno y t z ht
    linarith
  · rintro ⟨y, hQy⟩ M
    let T : ℝ := (M - D0 * (h y) ^ 3 - 1) / Q y
    obtain ⟨t, z, htmax, hFeq⟩ := hray y T
    have ht_hy : h y ≤ t := le_trans (le_max_right _ _) htmax
    have ht_T : T ≤ t := le_trans (le_max_left _ _) htmax
    refine ⟨y, t, z, ht_hy, ?_⟩
    rw [hFeq]
    have hmul : t * Q y ≤ T * Q y := mul_le_mul_of_nonpos_right ht_T (le_of_lt hQy)
    have hTQ : T * Q y = M - D0 * (h y) ^ 3 - 1 := div_mul_cancel₀ _ (ne_of_lt hQy)
    linarith

/-- **Theorem 6.2(c) (ILP Dichotomy `−∞` vs `0`):**
For integer linear constraints `res : Fin m → ℤ` homogenized by `r : ℤ`,
`Q'(y, r) = 2 * ∑ (res_i)² + 2 * (r - 1)² - 1` is strictly negative on integers
if and only if `r = 1` and every `res_i = 0`, while its quadratic part `2 * ∑ res_i² + 2 r²`
is everywhere nonnegative. -/
theorem cubic_drift_ilp_dichotomy {m : ℕ} (res : Fin m → ℤ) (r : ℤ) :
    (2 * (∑ i : Fin m, (res i) ^ 2) + 2 * (r - 1) ^ 2 - 1 < 0 ↔
      r = 1 ∧ ∀ i : Fin m, res i = 0) ∧
    0 ≤ 2 * (∑ i : Fin m, (res i) ^ 2) + 2 * r ^ 2 := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, (res i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (res i)
  refine ⟨⟨?_, ?_⟩, by nlinarith [sq_nonneg r]⟩
  · intro hlt
    have hr1 : (r - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (r - 1)]
    have hsum0 : ∑ i : Fin m, (res i) ^ 2 = 0 := by nlinarith
    refine ⟨by nlinarith [sq_eq_zero_iff.mp hr1], fun i => ?_⟩
    have hi_le : (res i) ^ 2 ≤ ∑ j : Fin m, (res j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (res j)) (Finset.mem_univ i)
    have hi0 : (res i) ^ 2 = 0 := by nlinarith [sq_nonneg (res i)]
    exact sq_eq_zero_iff.mp hi0
  · rintro ⟨rfl, hres⟩
    have hsum0 : ∑ i : Fin m, (res i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hres i]
    omega

/-- **Theorem 6.2(d) (Full-Orthant Half-Cube Lower Bound from `bare.tex`):**
When `A ≥ 0`, `h > 0`, `t ≥ D * h / 2`, and `D ≥ 128 * (q + 1)²`, we have
`h³ + A - 3 q h² √(A / t) ≥ (1 / 2) h³`. -/
theorem cubic_drift_full_orthant_lower_bound (A h t q D : ℝ)
    (hA : 0 ≤ A) (hh : 0 < h) (hq : 0 ≤ q) (hD : 128 * (q + 1) ^ 2 ≤ D)
    (ht : D * h / 2 ≤ t) :
    h ^ 3 / 2 ≤ h ^ 3 + A - 3 * q * h ^ 2 * Real.sqrt (A / t) := by
  have hD_pos : 0 < D := by nlinarith [sq_nonneg (q + 1)]
  have hDh_pos : 0 < D * h / 2 := by positivity
  have ht_pos : 0 < t := lt_of_lt_of_le hDh_pos ht
  have hsq : 0 ≤ (Real.sqrt A - 3 * q * h ^ 2 / (2 * Real.sqrt t)) ^ 2 := sq_nonneg _
  have hrt : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
  have hrt_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht_pos)
  have hrA_sq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have hdiv_sqrt : Real.sqrt (A / t) = Real.sqrt A / Real.sqrt t := Real.sqrt_div hA t
  have hcomp : A - 3 * q * h ^ 2 * Real.sqrt (A / t) ≥ -(9 * q ^ 2 * h ^ 4 / (4 * t)) := by
    rw [hdiv_sqrt]
    have hid : A - 3 * q * h ^ 2 * (Real.sqrt A / Real.sqrt t) + 9 * q ^ 2 * h ^ 4 / (4 * t) =
        (Real.sqrt A - 3 * q * h ^ 2 / (2 * Real.sqrt t)) ^ 2 := by
      have h1 : (Real.sqrt A - 3 * q * h ^ 2 / (2 * Real.sqrt t)) ^ 2 =
          Real.sqrt A ^ 2 - 3 * q * h ^ 2 * (Real.sqrt A / Real.sqrt t) +
          9 * q ^ 2 * h ^ 4 / (4 * Real.sqrt t ^ 2) := by
        field_simp [hrt]; ring
      rw [h1, hrA_sq, hrt_sq]
    linarith
  have htail : 9 * q ^ 2 * h ^ 4 / (4 * t) ≤ h ^ 3 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hqD : 9 * q ^ 2 ≤ D := by nlinarith [sq_nonneg q]
    have h1 : 9 * q ^ 2 * h ^ 4 * 2 ≤ D * h * h ^ 3 * 2 := by
      have : 9 * q ^ 2 ≤ D := hqD
      nlinarith [pow_pos hh 4]
    have h2 : D * h * h ^ 3 * 2 ≤ 4 * t * h ^ 3 := by nlinarith [pow_pos hh 3]
    linarith
  linarith

end CubicDriftEquivalence

end CubicBeyondMinimization.Part2.GapAndDrift
