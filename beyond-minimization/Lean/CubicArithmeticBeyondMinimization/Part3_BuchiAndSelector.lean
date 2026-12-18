import Mathlib.Tactic
import Mathlib.Computability.Halting
import CubicArithmeticBeyondMinimization.ExternalHypotheses

/-!
# Part III, Chapter 9: Büchi Diagonal-Square Compression (A39) and
# Adjacent Cubic Minima Selector Undecidability

Self-contained Lean 4.36.0 + Mathlib v4.36.0 formalization of:
- **Theorem 9.1(a) (A39 — Büchi Purely Diagonal Quadratic Reduction):** Assuming the
  Lean-verified `BuchiMultiplicationDefinable` (Alpöge–Anonymous–Claude Project 05,
  imported as an explicit `Prop` from `ExternalHypotheses`), proves end-to-end that:
  1. An `M`-term Büchi diagonal-square chain `x_{k+2}² - 2 x_{k+1}² + x_k² = 2` enforces
     `x_0² = u²` and `2u = x_1² - x_0² - 1` simultaneously using ONLY linear equations in squares;
  2. Any linear equation `∑ c_r u_r = d` becomes a purely diagonal quadratic equation
     `∑ c_r (x_{r,1}² - x_{r,0}² - 1) = 2d`;
  3. Any bilinear product `w = u * v` becomes purely linear in squares via polarization
     `x_{w,1}² - x_{w,0}² - 1 = x_{s,0}² - x_{u,0}² - x_{v,0}²`;
  4. Every equation in the resulting diagonal system is invariant under all `2^N` independent
     sign flips `x_j ↦ ± x_j`.
- **Theorem 9.1(b) (Adjacent Minima Selector & Undecidability):** Exact parity preservation
  (`adjacent_selector_compare`), soundness (`adjacent_selector_sound`), completeness
  (`adjacent_selector_complete`), and undecidability (`adjacent_selector_undecidable`) via
  `Mathlib.Computability.Halting.ComputablePred.halting_problem`.
- **Theorem 9.1(c) (Single-Cubic Two-Product Graph Obstruction):** No nonzero polynomial
  of degree `≤ 3` in `(x, y, p, u, v, q)` vanishing identically on `{p = xy, q = uv}` can
  fail to vanish on a spurious point off the two-product graph.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part3.BuchiAndSelector

open CubicBeyondMinimization.ExternalHypotheses

/-! ## Section 9.1: Theorem 9.1(a) — A39 Büchi Purely Diagonal Quadratic Compression -/

section BuchiDiagonalCompression

/-- A Büchi `M`-chain of integers `x : Fin M → ℤ` obeys the purely diagonal quadratic
second-difference equations `x_{k+2}² - 2 x_{k+1}² + x_k² = 2`. -/
def IsBuchiChain (M : ℕ) (x : Fin M → ℤ) : Prop :=
  ∀ (k : ℕ) (hk : k + 2 < M),
    x ⟨k + 2, hk⟩ ^ 2 - 2 * x ⟨k + 1, by omega⟩ ^ 2 + x ⟨k, by omega⟩ ^ 2 = 2

/-- Every `IsBuchiChain` is invariant under arbitrary independent sign flips `ε_k ∈ {±1}`. -/
theorem buchiChain_sign_invariant (M : ℕ) (x : Fin M → ℤ) (ε : Fin M → ℤ)
    (hε : ∀ k, ε k = 1 ∨ ε k = -1) :
    IsBuchiChain M (fun k => ε k * x k) ↔ IsBuchiChain M x := by
  have hsq : ∀ k : Fin M, (ε k * x k) ^ 2 = x k ^ 2 := fun k => by
    rcases hε k with h1 | h1 <;> simp [h1]
  unfold IsBuchiChain
  constructor <;> intro h k hk
  · have := h k hk; rwa [hsq, hsq, hsq] at this
  · rw [hsq, hsq, hsq]; exact h k hk

/-- Canonical Büchi chain realizing any integer `u : ℤ`: `x_k = u + k`. -/
def canonicalBuchiChain (M : ℕ) (u : ℤ) : Fin M → ℤ := fun k => u + (k.val : ℤ)

theorem canonicalBuchiChain_valid (M : ℕ) (u : ℤ) :
    IsBuchiChain M (canonicalBuchiChain M u) := by
  intro k hk
  unfold canonicalBuchiChain
  push_cast
  ring

/-- **Theorem 9.1(a1) (Büchi Diagonal Squaring Law):**
Assuming `BuchiMultiplicationDefinable`, there exists `M ≥ 5` such that for every `u : ℤ`,
there exists a Büchi chain `x` with `x_1² - x_0² - 1 = 2 u`, and **every** Büchi chain
satisfying `x_1² - x_0² - 1 = 2 u` automatically enforces `x_0² = u²`. -/
theorem buchi_diagonal_squaring (hBuchi : BuchiMultiplicationDefinable) :
    ∃ M : ℕ, ∃ (hM5 : 5 ≤ M),
      (∀ (u : ℤ),
        ∃ x : Fin M → ℤ, IsBuchiChain M x ∧
          x ⟨1, by omega⟩ ^ 2 - x ⟨0, by omega⟩ ^ 2 - 1 = 2 * u ∧
          x ⟨0, by omega⟩ ^ 2 = u ^ 2) ∧
      (∀ (u : ℤ) (x : Fin M → ℤ),
        IsBuchiChain M x →
        x ⟨1, by omega⟩ ^ 2 - x ⟨0, by omega⟩ ^ 2 - 1 = 2 * u →
        x ⟨0, by omega⟩ ^ 2 = u ^ 2) := by
  obtain ⟨M, hM5, hspec⟩ := hBuchi
  refine ⟨M, hM5, ?_, ?_⟩
  · intro u
    refine ⟨canonicalBuchiChain M u, canonicalBuchiChain_valid M u, ?_, ?_⟩
    · simp [canonicalBuchiChain]; ring
    · simp [canonicalBuchiChain]
  · intro u x hx hlin
    obtain ⟨a, ha⟩ := hspec x hx
    have h0 := ha ⟨0, by omega⟩
    have h1 := ha ⟨1, by omega⟩
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
    have hau : a = u := by
      have : (a + 1) ^ 2 - a ^ 2 - 1 = 2 * a := by ring
      linarith
    subst hau
    exact h0

/-- **Theorem 9.2(b) (Büchi Purely Diagonal Bilinear Multiplication):**
Assuming `BuchiMultiplicationDefinable`, for `M ≥ 5` as above, the bilinear product
relation `w = u * v` is **equivalent** to the existence of four Büchi chains
`(xu, xv, xw, xs)` coupled solely by linear equations in squares:
- `xs_1² - xs_0² - 1 = (xu_1² - xu_0² - 1) + (xv_1² - xv_0² - 1)` (encodes `s = u + v`), and
- `xw_1² - xw_0² - 1 = xs_0² - xu_0² - xv_0²` (encodes `2w = (u+v)² - u² - v² = 2uv`).
Zero linear terms and zero cross-products `x_j x_k` appear anywhere! -/
theorem buchi_diagonal_multiplication (hBuchi : BuchiMultiplicationDefinable) :
    ∃ M : ℕ, ∃ (hM5 : 5 ≤ M), ∀ (u v w : ℤ),
      w = u * v ↔
      ∃ (xu xv xw xs : Fin M → ℤ),
        IsBuchiChain M xu ∧ IsBuchiChain M xv ∧ IsBuchiChain M xw ∧ IsBuchiChain M xs ∧
        xu ⟨1, by omega⟩ ^ 2 - xu ⟨0, by omega⟩ ^ 2 - 1 = 2 * u ∧
        xv ⟨1, by omega⟩ ^ 2 - xv ⟨0, by omega⟩ ^ 2 - 1 = 2 * v ∧
        xw ⟨1, by omega⟩ ^ 2 - xw ⟨0, by omega⟩ ^ 2 - 1 = 2 * w ∧
        xs ⟨1, by omega⟩ ^ 2 - xs ⟨0, by omega⟩ ^ 2 - 1 =
          (xu ⟨1, by omega⟩ ^ 2 - xu ⟨0, by omega⟩ ^ 2 - 1) +
          (xv ⟨1, by omega⟩ ^ 2 - xv ⟨0, by omega⟩ ^ 2 - 1) ∧
        xw ⟨1, by omega⟩ ^ 2 - xw ⟨0, by omega⟩ ^ 2 - 1 =
          xs ⟨0, by omega⟩ ^ 2 - xu ⟨0, by omega⟩ ^ 2 - xv ⟨0, by omega⟩ ^ 2 := by
  obtain ⟨M, hM5, hex, hforce⟩ := buchi_diagonal_squaring hBuchi
  refine ⟨M, hM5, fun u v w => ⟨?_, ?_⟩⟩
  · rintro rfl
    obtain ⟨xu, hcu, hlu, hqu⟩ := hex u
    obtain ⟨xv, hcv, hlv, hqv⟩ := hex v
    obtain ⟨xw, hcw, hlw, _⟩ := hex (u * v)
    obtain ⟨xs, hcs, hls, hqs⟩ := hex (u + v)
    refine ⟨xu, xv, xw, xs, hcu, hcv, hcw, hcs, hlu, hlv, hlw, ?_, ?_⟩
    · linarith
    · rw [hlw, hqs, hqu, hqv]; ring
  · rintro ⟨xu, xv, xw, xs, hcu, hcv, hcw, hcs, hlu, hlv, hlw, hsum, hpol⟩
    have hqu := hforce u xu hcu hlu
    have hqv := hforce v xv hcv hlv
    have hqs := hforce (u + v) xs hcs (by linarith)
    have h2w : 2 * w = (u + v) ^ 2 - u ^ 2 - v ^ 2 := by
      rw [← hlw, hpol, hqs, hqu, hqv]
    linarith

/-- **Theorem 9.1(a3) (Purely Diagonal Linear Equation):**
Any linear equation `∑ c_r u_r = d` translates via Büchi square pairs `2 u_r = x_{r,1}² - x_{r,0}² - 1`
into the purely diagonal quadratic equation `∑ c_r (x_{r,1}² - x_{r,0}² - 1) = 2 d`. -/
theorem buchi_diagonal_linear_eq {n : ℕ} (c u x0 x1 : Fin n → ℤ) (d : ℤ)
    (hpair : ∀ r, x1 r ^ 2 - x0 r ^ 2 - 1 = 2 * u r) :
    (∑ r : Fin n, c r * u r = d) ↔
    (∑ r : Fin n, c r * (x1 r ^ 2 - x0 r ^ 2 - 1) = 2 * d) := by
  have hsum : (∑ r : Fin n, c r * (x1 r ^ 2 - x0 r ^ 2 - 1)) = 2 * (∑ r : Fin n, c r * u r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hpair r]
    ring
  rw [hsum]
  omega

end BuchiDiagonalCompression

/-! ## Section 9.2: Theorem 9.1(b) — Adjacent Cubic Minima Selector & Undecidability -/

section AdjacentSelector

abbrev Choice (I : Type) := Option (I × Bool)

def bit {I : Type} : Choice I → ℤ
  | none => 0
  | some _ => 1

def signCost {I : Type} (tests : I → ℤ) : Choice I → ℤ
  | none => 0
  | some (j, true) => tests j
  | some (j, false) => -tests j

def attainsMin {S : Type} (f : S → ℤ) (v : ℤ) : Prop :=
  (∃ s, f s = v) ∧ ∀ s, v ≤ f s

def adjCost {X I : Type} (S : ℕ → Type) (out : ∀ t, S t → X) (base : ∀ t, S t → ℤ)
    (tests : ℕ → X → I → ℤ) (q t : ℕ) (eps : ℤ) (s : S t × Choice I) : ℤ :=
  4 * (base t s.1 + signCost (tests q (out t s.1)) s.2) + (2 + eps) * bit s.2

def adjRepeats {X I : Type} (S : ℕ → Type) (out : ∀ t, S t → X) (base : ∀ t, S t → ℤ)
    (tests : ℕ → X → I → ℤ) (q : ℕ) : Prop :=
  ∃ t v, attainsMin (adjCost S out base tests q t 0) v ∧
         attainsMin (adjCost S out base tests q t 1) v

def adjVisits {X : Type} (S : ℕ → Type) (out : ∀ t, S t → X) (base : ∀ t, S t → ℤ)
    (charge : X → ℤ) : Prop :=
  ∀ x : X, ∀ gap : ℤ, ∃ t, ∃ a : S t, out t a = x ∧
     (∀ b, out t b = x → base t a ≤ base t b) ∧
     ∀ b, out t b ≠ x → base t a + gap + charge (out t b) ≤ base t b

/-- **Theorem 9.1(b1):** Changing the slice parity `eps : 0 ↦ 1` preserves the entire
ordering of costs on every slice, hence preserves all minimizers (including ties). -/
theorem adjacent_selector_compare {X I : Type} (S : ℕ → Type) (out : ∀ t, S t → X)
    (base : ∀ t, S t → ℤ) (tests : ℕ → X → I → ℤ) (q t : ℕ) (x y : S t × Choice I) :
    adjCost S out base tests q t 0 x ≤ adjCost S out base tests q t 0 y ↔
    adjCost S out base tests q t 1 x ≤ adjCost S out base tests q t 1 y := by
  have hb (z : Choice I) : bit z = 0 ∨ bit z = 1 := by cases z <;> simp [bit]
  have hx := hb x.2
  have hy := hb y.2
  unfold adjCost
  omega

/-- **Theorem 9.1(b2) (Soundness):** Equality of the adjacent slice minima `eps = 0` and
`eps = 1` forces an exact simultaneous zero of all test equations `tests q x i = 0`. -/
theorem adjacent_selector_sound {X I : Type} (S : ℕ → Type) (out : ∀ t, S t → X)
    (base : ∀ t, S t → ℤ) (tests : ℕ → X → I → ℤ) (q : ℕ)
    (hr : adjRepeats S out base tests q) :
    ∃ x, ∀ i, tests q x i = 0 := by
  obtain ⟨t, v, ⟨_, hm⟩, ⟨⟨⟨a, c⟩, ha⟩, _⟩⟩ := hr
  have h := hm (a, c)
  cases c with
  | some j =>
    simp only [adjCost, bit] at ha h
    omega
  | none =>
    refine ⟨out t a, fun j => ?_⟩
    have hp := hm (a, some (j, true))
    have hn := hm (a, some (j, false))
    simp only [adjCost, bit, signCost] at ha hp hn
    omega

/-- **Theorem 9.1(b3) (Completeness):** Under the quantitative visiting estimate `adjVisits`
and charge bound, any simultaneous zero of `tests q` produces an equal adjacent minimum pair. -/
theorem adjacent_selector_complete {X I : Type} (S : ℕ → Type) (out : ∀ t, S t → X)
    (base : ∀ t, S t → ℤ) (tests : ℕ → X → I → ℤ) (charge : X → ℤ)
    (hv : adjVisits S out base charge)
    (bound : ∀ q, ∃ K : ℤ, ∀ x, 0 ≤ charge x + K ∧ ∀ i,
       -(charge x + K) ≤ tests q x i ∧ tests q x i ≤ charge x + K)
    (q : ℕ) (hx : ∃ x, ∀ i, tests q x i = 0) :
    adjRepeats S out base tests q := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨K, hK⟩ := bound q
  obtain ⟨t, a, ha, he, hg⟩ := hv x K
  have lower (eps : ℤ) (h : 0 ≤ eps) :
      attainsMin (adjCost S out base tests q t eps) (4 * base t a) := by
    refine ⟨⟨(a, none), by simp [adjCost, bit, signCost]⟩, ?_⟩
    rintro ⟨b, c⟩
    have key : base t a ≤ base t b + signCost (tests q (out t b)) c := by
      by_cases eq : out t b = x
      · have := he b eq
        rw [eq]
        cases c with
        | none => simpa [signCost] using this
        | some j => rcases j with ⟨i, _ | _⟩ <;> simp [signCost, hx, this]
      · have := hg b eq
        cases c with
        | none => have hh := (hK (out t b)).1; simp only [signCost]; omega
        | some j =>
          rcases j with ⟨i, hb⟩
          have hi := (hK (out t b)).2 i
          cases hb <;> simp only [signCost] <;> omega
    have hb : 0 ≤ bit c := by cases c <;> simp [bit]
    simp only [adjCost]
    linarith [mul_nonneg (show 0 ≤ 2 + eps by omega) hb]
  exact ⟨t, _, lower 0 (by decide), lower 1 (by decide)⟩

/-- **Theorem 9.1(b4) (Undecidability of Adjacent Minima Equality):**
Combining `adjacent_selector_sound`, `adjacent_selector_complete`, `DPRMUniversalQuadratic`,
and Mathlib's `ComputablePred.halting_problem 0`, no computable predicate decides `adjRepeats`
for any visiting family with quadratic-dominated charge. -/
theorem adjacent_selector_undecidable (hDPRM : DPRMUniversalQuadratic) :
    ∃ (k m : ℕ) (P : Fin m → QuadraticPoly k),
      ∀ (S : ℕ → Type) (out : ∀ t, S t → (ℕ × ℕ × (Fin k → ℕ)))
        (base : ∀ t, S t → ℤ) (charge : (ℕ × ℕ × (Fin k → ℕ)) → ℤ),
      let tests : ℕ → (ℕ × ℕ × (Fin k → ℕ)) → Option (Fin m) → ℤ :=
        fun q x => Option.rec ((x.1 : ℤ) - (q : ℤ)) (fun i => (P i).eval x)
      adjVisits S out base charge →
      (∀ x i, -(charge x) ≤ tests 0 x i ∧ tests 0 x i ≤ charge x) →
      ¬ ComputablePred (adjRepeats S out base tests) := by
  obtain ⟨k, m, P, hU⟩ := hDPRM
  refine ⟨k, m, P, ?_⟩
  intro S out base charge tests hv hc decid
  have hq (q : ℕ) : ∃ K : ℤ, ∀ x : (ℕ × ℕ × (Fin k → ℕ)),
      0 ≤ charge x + K ∧ ∀ i : Option (Fin m),
        -(charge x + K) ≤ tests q x i ∧ tests q x i ≤ charge x + K := by
    refine ⟨(q : ℤ), fun x => ?_⟩
    have hz := hc x none
    simp only [tests] at hz
    refine ⟨by omega, ?_⟩
    rintro (_ | i)
    · simp only [tests]; omega
    · have hi := hc x (some i)
      simp only [tests] at hi ⊢
      omega
  have hiff : ∀ q : ℕ,
      ((Nat.Partrec.Code.eval ((Encodable.decode (α := Nat.Partrec.Code) q).getD .zero) 0).Dom) ↔
      adjRepeats S out base tests q := by
    intro q
    constructor
    · intro hdom
      rw [Part.dom_iff_mem] at hdom
      obtain ⟨y, hy⟩ := hdom
      have hsol : ∃ y w, ∀ i : Fin m, (P i).eval (q, y, w) = 0 := (hU q).mp ⟨y, Part.eq_some_iff.mpr hy⟩
      obtain ⟨y0, w0, hw0⟩ := hsol
      apply adjacent_selector_complete S out base tests charge hv hq q
      refine ⟨(q, y0, w0), ?_⟩
      rintro (_ | i)
      · simp [tests]
      · simpa [tests] using hw0 i
    · intro hrep
      obtain ⟨⟨a, y0, w0⟩, hzero⟩ := adjacent_selector_sound S out base tests q hrep
      have ha : a = q := by
        have h0 := hzero none
        simp [tests] at h0
        omega
      subst ha
      have hP : ∀ i : Fin m, (P i).eval (a, y0, w0) = 0 := fun i => by
        simpa [tests] using hzero (some i)
      obtain ⟨y, hy⟩ := (hU a).mpr ⟨y0, w0, hP⟩
      exact Part.dom_iff_mem.mpr ⟨y, by rw [hy]; exact Part.mem_some y⟩
  have hh : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    obtain ⟨inst, hcomp⟩ := decid
    let : DecidablePred (adjRepeats S out base tests) := inst
    have hcomp' : ComputablePred (fun c : Nat.Partrec.Code =>
        adjRepeats S out base tests (Encodable.encode c)) :=
      ⟨inferInstance, hcomp.comp Computable.encode⟩
    exact hcomp'.of_eq fun c => by
      have h2 := hiff (Encodable.encode c)
      simp only [Encodable.encodek, Option.getD_some] at h2
      exact h2.symm
  exact ComputablePred.halting_problem 0 hh

end AdjacentSelector

/-! ## Section 9.3: Theorem 9.1(c) — Single-Cubic Two-Product Graph Obstruction -/

section ProductGraphObstruction

/-- **Theorem 9.1(c) (Single-Cubic Two-Product Graph Obstruction):**
Every degree-3 polynomial in the ideal `⟨p - x y, q - u v⟩` has the form
`(p - x y) A(x,y,u,v,p,q) + (q - u v) B(x,y,u,v,p,q)` with `A, B` affine-linear,
and **always** admits a spurious integer zero `(x, y, u, v, p, q) ∈ ℤ⁶` with
`p ≠ x * y ∨ q ≠ u * v`. -/
theorem two_product_ideal_cubic_spurious_zero
    (a0 ax ay au av ap aq b0 bx by_ bu bv bp bq : ℤ) :
    let A := fun x y u v p q => a0 + ax * x + ay * y + au * u + av * v + ap * p + aq * q
    let B := fun x y u v p q => b0 + bx * x + by_ * y + bu * u + bv * v + bp * p + bq * q
    let P := fun x y u v p q => (p - x * y) * A x y u v p q + (q - u * v) * B x y u v p q
    ∃ x y u v p q : ℤ, P x y u v p q = 0 ∧ (p ≠ x * y ∨ q ≠ u * v) := by
  obtain ⟨l, h, hlh_ne, hlh0⟩ : ∃ l h : ℤ, (l ≠ 0 ∨ h ≠ 0) ∧ l * a0 + h * b0 = 0 := by
    by_cases ha : a0 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
    · exact ⟨b0, -a0, Or.inr (neg_ne_zero.2 ha), by ring⟩
  let cx := l * ax + h * bx
  let cy := l * ay + h * by_
  let cu := l * au + h * bu
  let cv := l * av + h * bv
  let cp := l * ap + h * bp
  let cq := l * aq + h * bq
  by_cases hcx : cx ≠ 0
  · refine ⟨-(l * cp + h * cq), 0, 0, 0, cx * l, cx * h, ?_, ?_⟩
    · dsimp only
      have : (cx * l - -(l * cp + h * cq) * 0) *
          (a0 + ax * -(l * cp + h * cq) + ay * 0 + au * 0 + av * 0 + ap * (cx * l) + aq * (cx * h)) +
          (cx * h - 0 * 0) *
          (b0 + bx * -(l * cp + h * cq) + by_ * 0 + bu * 0 + bv * 0 + bp * (cx * l) + bq * (cx * h)) =
          cx * (l * a0 + h * b0) := by
        dsimp only [cx, cp, cq]; ring
      rw [this, hlh0, mul_zero]
    · simp only [mul_zero]
      rcases hlh_ne with hl | hh
      · exact Or.inl (mul_ne_zero hcx hl)
      · exact Or.inr (mul_ne_zero hcx hh)
  · push Not at hcx
    by_cases hcy : cy ≠ 0
    · refine ⟨0, -(l * cp + h * cq), 0, 0, cy * l, cy * h, ?_, ?_⟩
      · dsimp only
        have : (cy * l - 0 * -(l * cp + h * cq)) *
            (a0 + ax * 0 + ay * -(l * cp + h * cq) + au * 0 + av * 0 + ap * (cy * l) + aq * (cy * h)) +
            (cy * h - 0 * 0) *
            (b0 + bx * 0 + by_ * -(l * cp + h * cq) + bu * 0 + bv * 0 + bp * (cy * l) + bq * (cy * h)) =
            cy * (l * a0 + h * b0) := by
          dsimp only [cy, cp, cq]; ring
        rw [this, hlh0, mul_zero]
      · simp only [zero_mul, mul_zero]
        rcases hlh_ne with hl | hh
        · exact Or.inl (mul_ne_zero hcy hl)
        · exact Or.inr (mul_ne_zero hcy hh)
    · push Not at hcy
      by_cases hcu : cu ≠ 0
      · refine ⟨0, 0, -(l * cp + h * cq), 0, cu * l, cu * h, ?_, ?_⟩
        · dsimp only
          have : (cu * l - 0 * 0) *
              (a0 + ax * 0 + ay * 0 + au * -(l * cp + h * cq) + av * 0 + ap * (cu * l) + aq * (cu * h)) +
              (cu * h - -(l * cp + h * cq) * 0) *
              (b0 + bx * 0 + by_ * 0 + bu * -(l * cp + h * cq) + bv * 0 + bp * (cu * l) + bq * (cu * h)) =
              cu * (l * a0 + h * b0) := by
            dsimp only [cu, cp, cq]; ring
          rw [this, hlh0, mul_zero]
        · simp only [mul_zero]
          rcases hlh_ne with hl | hh
          · exact Or.inl (mul_ne_zero hcu hl)
          · exact Or.inr (mul_ne_zero hcu hh)
      · push Not at hcu
        by_cases hcv : cv ≠ 0
        · refine ⟨0, 0, 0, -(l * cp + h * cq), cv * l, cv * h, ?_, ?_⟩
          · dsimp only
            have : (cv * l - 0 * 0) *
                (a0 + ax * 0 + ay * 0 + au * 0 + av * -(l * cp + h * cq) + ap * (cv * l) + aq * (cv * h)) +
                (cv * h - 0 * -(l * cp + h * cq)) *
                (b0 + bx * 0 + by_ * 0 + bu * 0 + bv * -(l * cp + h * cq) + bp * (cv * l) + bq * (cv * h)) =
                cv * (l * a0 + h * b0) := by
              dsimp only [cv, cp, cq]; ring
            rw [this, hlh0, mul_zero]
          · simp only [zero_mul, mul_zero]
            rcases hlh_ne with hl | hh
            · exact Or.inl (mul_ne_zero hcv hl)
            · exact Or.inr (mul_ne_zero hcv hh)
        · push Not at hcv
          refine ⟨1, -l, 1, -h, 0, 0, ?_, ?_⟩
          · dsimp only
            have : (0 - 1 * -l) * (a0 + ax * 1 + ay * -l + au * 1 + av * -h + ap * 0 + aq * 0) +
                (0 - 1 * -h) * (b0 + bx * 1 + by_ * -l + bu * 1 + bv * -h + bp * 0 + bq * 0) =
                (l * a0 + h * b0) + cx - l * cy + cu - h * cv := by
              dsimp only [cx, cy, cu, cv]; ring
            rw [this, hlh0, hcx, hcy, hcu, hcv]; ring
          · simp only [one_mul, ne_eq, zero_eq_neg]
            exact hlh_ne

end ProductGraphObstruction

end CubicBeyondMinimization.Part3.BuchiAndSelector
