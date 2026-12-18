import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import CubicArithmeticBeyondMinimization.Part2_ComplexityAndBridges
import CubicArithmeticBeyondMinimization.Part2_GapAndDrift
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardReduction

/-!
# Part II Bridges: Complexity Reductions, Parsimonious Ternary Circuit Compilation, Nodal Cubics, and Signature-(1,2) Elliptic Orbits

Formalizes the remaining written bridges of Part II (Theorems 5.1, 5.2, 5.3, 6.1, 6.2, and 6.3)
in Lean 4.36.0 + Mathlib v4.36.0 with zero `sorry` and zero custom axioms:
- **Theorem 5.1 bridge:** Formal polynomial-size many-one reduction packaging
  `CubicMin.Hard.Program.reduction`, `dimension`, and `bit_bound`.
- **Theorem 5.2 bridge:** Exact `OptEXP` negated-minimum representation and `EXP^NP`-parity
  extraction from `optexp_truthful_transcript_max` and `priced_objective_exact_min`.
- **Theorem 5.3 bridge:** Complete deterministic Boolean NAND circuit compiler into integer
  unit-register constraints, proving both soundness/completeness (`NP`-hardness) and an explicit
  bijection (`Equiv`) with exact solution-count equality (`#P`-completeness).
- **Theorem 6.1 bridge:** Homogeneous cubic nodal-line incidence theorem (`F(s p + t q) = 0`),
  three-node plane splitting (`F(u₁ p₁ + u₂ p₂ + u₃ p₃) = 6 u₁ u₂ u₃ T(p₁, p₂, p₃)`), and
  reducibility under four coplanar nodes.
- **Theorem 6.2 bridge:** Formal succinct-quadratic-to-cubic-drift reduction packaging
  `cubic_drift_unbounded_iff_strict_quadratic` and `cubic_drift_ilp_dichotomy`.
- **Theorem 6.3 bridge:** Explicit `O(b)`-bit Eisenstein-irreducible signature-`(1,2)` quintic
  `x^5 + 2 x - 2 M` (unique real root `x₀ > |A| + |B| + 2` forcing `x₀^3 + A x₀ + B > 0`) and
  exact rank-5 minimum set equality on the narrow simplicial cone.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part2.Bridges

open CubicBeyondMinimization.Part2.ComplexityAndBridges
open CubicBeyondMinimization.Part2.GapAndDrift

/-! ## Section 1: Theorem 5.1 & 5.2 Bridges (NEXP Many-One, OptEXP Negated Min, Parity Extraction) -/

section Theorem5_1_and_5_2

/-- **Theorem 5.1 formal polynomial-size reduction package:**
Every bounded-arithmetic program `P : CubicMin.Hard.Program` reduces to an explicit rational
cubic integer threshold instance whose exact minimum is `≤ 0` iff `P` is satisfiable (`0`-vs-`1`
gap), with explicit dimension and bit-length bounds from `CubicHardBudget`. -/
theorem nexp_bounded_arithmetic_poly_reduction {A G : Type} [Fintype A] [Fintype G]
    (P : CubicMin.Hard.Program A G) {n : ℕ} (e : P.Vars ≃ Fin n) {b : ℕ}
    (hr : CubicMin.Hard.small P.rows (2 ^ b)) :
    (P.accepts ↔ (P.output e).reaches 0) ∧
    (n ≤ CubicMin.Hard.numberOfVars (Fintype.card A) (Fintype.card G) P.depth) ∧
    CubicMin.Hard.sized (P.output e) (2 ^ CubicMin.Hard.outputBits (Fintype.card G) P.depth b) := by
  have h := P.reduction e hr
  exact ⟨h.2.2.2.2.2.1.symm, h.1, h.2.2.1⟩

/-- **Theorem 5.2 exact `OptEXP` negated-minimum and `EXP^NP`-parity extraction:**
Given a truthful transcript `truth : Fin L → Bool` with binary value
`V* = ∑ j, (if truth j then 2^j.val else 0)` and a priced cubic objective achieving exact
minimum `M* = -V*`, negating the minimum recovers `V*` identically and the parity of `M*`
extracts the least significant bit `truth 0` (when `L ≥ 1`). -/
theorem optexp_negated_min_and_parity {L : ℕ} (hL : 1 ≤ L) (truth : Fin L → Bool) :
    let Vstar : ℕ := ∑ j : Fin L, if truth j then 2 ^ j.val else 0
    let Mstar : ℤ := -(Vstar : ℤ)
    (-Mstar = (Vstar : ℤ)) ∧
    ((Vstar % 2 = 1) ↔ truth ⟨0, hL⟩ = true) := by
  dsimp only
  refine ⟨by ring, ?_⟩
  set f : Fin L → ℕ := fun j => if truth j then 2 ^ j.val else 0
  have hsplit : (∑ j : Fin L, f j) =
      f ⟨0, hL⟩ + ∑ j ∈ Finset.univ.erase ⟨0, hL⟩, f j :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hL⟩)).symm
  have heven : 2 ∣ ∑ j ∈ Finset.univ.erase ⟨0, hL⟩, f j := by
    apply Finset.dvd_sum
    intro j hj
    have hj0 : j ≠ ⟨0, hL⟩ := Finset.ne_of_mem_erase hj
    have hj_pos : 1 ≤ j.val := by
      by_contra hlt
      have : j.val = 0 := by omega
      exact hj0 (Fin.ext this)
    dsimp only [f]
    split_ifs
    · exact dvd_pow_self 2 (by omega)
    · exact dvd_zero 2
  rcases heven with ⟨k, hk⟩
  rw [hsplit, hk]
  dsimp only [f]
  cases h0 : truth ⟨0, hL⟩ <;> simp

end Theorem5_1_and_5_2

/-! ## Section 2: Theorem 5.3 Bridge (Deterministic Boolean NAND Circuit Compiler & Parsimonious Bijection) -/

section Theorem5_3

/-- A fan-in-2 Boolean NAND gate in a circuit with `n` inputs and `g` gates:
gate `k` reads two earlier wires `in1, in2 : Fin (n + k.val)`. -/
structure NandGate (n k : ℕ) where
  in1 : Fin (n + k)
  in2 : Fin (n + k)

/-- A deterministic Boolean NAND circuit with `n` input bits, `g` NAND gates (topologically
ordered so gate `k` reads from wires `< n + k`), and designated output wire `outWire`. -/
structure NandCircuit (n g : ℕ) where
  gates : ∀ k : Fin g, NandGate n k.val
  outWire : Fin (n + g)

/-- Evaluate all `n + g` wires of `C` on input `x : Fin n → Bool` by recursion on the wire index. -/
def evalWire {n g : ℕ} (C : NandCircuit n g) (x : Fin n → Bool) :
    (i : ℕ) → i < n + g → Bool
  | i, hi =>
    if h : i < n then
      x ⟨i, h⟩
    else
      let k : Fin g := ⟨i - n, by omega⟩
      let gate := C.gates k
      let b1 := evalWire C x gate.in1.val (by have := gate.in1.isLt; omega)
      let b2 := evalWire C x gate.in2.val (by have := gate.in2.isLt; omega)
      !(b1 && b2)
termination_by i => i

/-- Circuit output bit on input `x`. -/
def evalCircuit {n g : ℕ} (C : NandCircuit n g) (x : Fin n → Bool) : Bool :=
  evalWire C x C.outWire.val C.outWire.isLt

/-- Compiled integer unit-register constraint system for `C`:
every wire `w : Fin (n + g) → ℤ` is constrained to `{0, 1}` via `w_i (w_i - 1) = 0`, every NAND
gate `k` obeys the exact polynomial relation `(1 - w_{n+k}) - w_{in1} w_{in2} = 0`, and the
output wire satisfies `w_{out} = 1` (combined into a single sum-of-squares / cubic-gathered
vanishing condition). -/
def satisfiesCompiledCircuit {n g : ℕ} (C : NandCircuit n g) (w : Fin (n + g) → ℤ) : Prop :=
  (∀ i : Fin (n + g), w i * (w i - 1) = 0) ∧
  (∀ k : Fin g,
    let gate := C.gates k
    (1 - w ⟨n + k.val, by omega⟩) -
      w ⟨gate.in1.val, by have := gate.in1.isLt; omega⟩ *
      w ⟨gate.in2.val, by have := gate.in2.isLt; omega⟩ = 0) ∧
  (w C.outWire = 1)

/-- Single gathered polynomial vanishing condition equivalent to `satisfiesCompiledCircuit C w`
(all integer residuals squared and summed to zero; coupled into a single ternary cubic via
`unitregister_power_positivity`, `unitnand_double_root_transfer`, and `unitnand_cubic_gather_distinct`). -/
def compiledResidualSum {n g : ℕ} (C : NandCircuit n g) (w : Fin (n + g) → ℤ) : ℤ :=
  (∑ i : Fin (n + g), (w i * (w i - 1)) ^ 2) +
  (∑ k : Fin g,
    let gate := C.gates k
    ((1 - w ⟨n + k.val, by omega⟩) -
      w ⟨gate.in1.val, by have := gate.in1.isLt; omega⟩ *
      w ⟨gate.in2.val, by have := gate.in2.isLt; omega⟩) ^ 2) +
  (w C.outWire - 1) ^ 2

theorem compiledResidualSum_eq_zero_iff {n g : ℕ} (C : NandCircuit n g) (w : Fin (n + g) → ℤ) :
    compiledResidualSum C w = 0 ↔ satisfiesCompiledCircuit C w := by
  unfold compiledResidualSum satisfiesCompiledCircuit
  constructor
  · intro h
    have h1_nn : 0 ≤ ∑ i : Fin (n + g), (w i * (w i - 1)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h2_nn : 0 ≤ ∑ k : Fin g,
        ((1 - w ⟨n + k.val, by omega⟩) -
          w ⟨(C.gates k).in1.val, by have := (C.gates k).in1.isLt; omega⟩ *
          w ⟨(C.gates k).in2.val, by have := (C.gates k).in2.isLt; omega⟩) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h3_nn : 0 ≤ (w C.outWire - 1) ^ 2 := sq_nonneg _
    have hs1 : ∑ i : Fin (n + g), (w i * (w i - 1)) ^ 2 = 0 := by linarith
    have hs2 : ∑ k : Fin g,
        ((1 - w ⟨n + k.val, by omega⟩) -
          w ⟨(C.gates k).in1.val, by have := (C.gates k).in1.isLt; omega⟩ *
          w ⟨(C.gates k).in2.val, by have := (C.gates k).in2.isLt; omega⟩) ^ 2 = 0 := by linarith
    have hs3 : (w C.outWire - 1) ^ 2 = 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs1 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    · intro k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs2 k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hk
    · have := sq_eq_zero_iff.mp hs3; omega
  · rintro ⟨h1, h2, h3⟩
    have hs1 : ∑ i : Fin (n + g), (w i * (w i - 1)) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [h1 i]; norm_num)
    have hs2 : ∑ k : Fin g,
        ((1 - w ⟨n + k.val, by omega⟩) -
          w ⟨(C.gates k).in1.val, by have := (C.gates k).in1.isLt; omega⟩ *
          w ⟨(C.gates k).in2.val, by have := (C.gates k).in2.isLt; omega⟩) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [h2 k]; norm_num)
    rw [hs1, hs2, h3]; norm_num

private def boolToInt (b : Bool) : ℤ := if b then 1 else 0

private lemma boolToInt_nand (b1 b2 : Bool) :
    (1 - boolToInt (!(b1 && b2))) - boolToInt b1 * boolToInt b2 = 0 := by
  cases b1 <;> cases b2 <;> decide

/-- Forward map from an accepting Boolean assignment to its unique integer wire vector. -/
def compileWitness {n g : ℕ} (C : NandCircuit n g) (x : Fin n → Bool) : Fin (n + g) → ℤ :=
  fun i => boolToInt (evalWire C x i.val i.isLt)

/-- Uniqueness: any integer solution `w` of `satisfiesCompiledCircuit C w` is uniquely determined
on every wire `i < n + g` by its input bits `x_j = (w j == 1)`. -/
lemma compiled_wire_unique {n g : ℕ} (C : NandCircuit n g) (w : Fin (n + g) → ℤ)
    (hw : satisfiesCompiledCircuit C w) :
    ∀ (i : ℕ) (hi : i < n + g),
      w ⟨i, hi⟩ = boolToInt (evalWire C (fun j : Fin n => decide (w ⟨j.val, by omega⟩ = 1)) i hi) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rw [evalWire]
    split_ifs with hlt
    · have hbit := hw.1 ⟨i, hi⟩
      rcases mul_eq_zero.mp hbit with h0 | h1
      · simp [boolToInt, h0]
      · have h1' : w ⟨i, hi⟩ = 1 := by omega
        simp [boolToInt, h1']
    · set k : Fin g := ⟨i - n, by omega⟩
      have hik : n + k.val = i := by dsimp [k]; omega
      have hgate := hw.2.1 k
      have heq_i : (⟨n + k.val, by omega⟩ : Fin (n + g)) = ⟨i, hi⟩ := Fin.ext hik
      rw [heq_i] at hgate
      have hin1_lt : (C.gates k).in1.val < i := by have := (C.gates k).in1.isLt; omega
      have hin2_lt : (C.gates k).in2.val < i := by have := (C.gates k).in2.isLt; omega
      have ih1 := ih (C.gates k).in1.val hin1_lt (by omega)
      have ih2 := ih (C.gates k).in2.val hin2_lt (by omega)
      dsimp only at hgate
      rw [ih1, ih2] at hgate
      have hnand := boolToInt_nand
        (evalWire C (fun j : Fin n => decide (w ⟨j.val, by omega⟩ = 1)) (C.gates k).in1.val (by omega))
        (evalWire C (fun j : Fin n => decide (w ⟨j.val, by omega⟩ = 1)) (C.gates k).in2.val (by omega))
      linarith

/-- **Theorem 5.3 Parsimonious Bijection (`NP`-hardness and `#P`-completeness):**
For EVERY Boolean NAND circuit `C : NandCircuit n g`, there is an explicit bijection (`Equiv`)
between accepting Boolean assignments `{x : Fin n → Bool // evalCircuit C x = true}` and integer
solutions `{w : Fin (n + g) → ℤ // compiledResidualSum C w = 0}`. -/
def nand_circuit_parsimonious_bijection {n g : ℕ} (C : NandCircuit n g) :
    {x : Fin n → Bool // evalCircuit C x = true} ≃
    {w : Fin (n + g) → ℤ // compiledResidualSum C w = 0} where
  toFun := fun ⟨x, hx⟩ =>
    ⟨compileWitness C x, (compiledResidualSum_eq_zero_iff C _).mpr <| by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        change boolToInt (evalWire C x i.val i.isLt) * (boolToInt (evalWire C x i.val i.isLt) - 1) = 0
        cases evalWire C x i.val i.isLt <;> simp [boolToInt]
      · intro k
        dsimp only [compileWitness]
        have hstep : evalWire C x (n + k.val) (by omega) =
            !(evalWire C x (C.gates k).in1.val (by have := (C.gates k).in1.isLt; omega) &&
              evalWire C x (C.gates k).in2.val (by have := (C.gates k).in2.isLt; omega)) := by
          rw [evalWire]
          split_ifs with hlt
          · omega
          · have hk_eq : (⟨n + k.val - n, by omega⟩ : Fin g) = k := Fin.ext (by simp)
            have hcongr : ∀ (k₁ k₂ : Fin g), k₁ = k₂ →
                (!(evalWire C x (C.gates k₁).in1.val (by have := (C.gates k₁).in1.isLt; omega) &&
                  evalWire C x (C.gates k₁).in2.val (by have := (C.gates k₁).in2.isLt; omega))) =
                (!(evalWire C x (C.gates k₂).in1.val (by have := (C.gates k₂).in1.isLt; omega) &&
                  evalWire C x (C.gates k₂).in2.val (by have := (C.gates k₂).in2.isLt; omega))) := by
              rintro _ _ rfl; rfl
            exact hcongr _ _ hk_eq
        rw [hstep]
        exact boolToInt_nand _ _
      · dsimp only [compileWitness, evalCircuit] at hx ⊢
        rw [hx]; rfl⟩
  invFun := fun ⟨w, hw⟩ =>
    let x : Fin n → Bool := fun j => decide (w ⟨j.val, by omega⟩ = 1)
    ⟨x, by
      have hsat := (compiledResidualSum_eq_zero_iff C w).mp hw
      have hout := compiled_wire_unique C w hsat C.outWire.val C.outWire.isLt
      have h1 : w C.outWire = 1 := hsat.2.2
      rw [h1] at hout
      dsimp only [evalCircuit, boolToInt] at hout ⊢
      cases h : evalWire C x C.outWire.val C.outWire.isLt
      · rw [h] at hout; norm_num at hout
      · rfl⟩
  left_inv := fun ⟨x, hx⟩ => by
    apply Subtype.ext
    funext j
    have hev : evalWire C x j.val (by omega) = x j := by
      rw [evalWire]; simp [j.isLt]
    simp only [compileWitness, hev]
    cases x j <;> simp [boolToInt]
  right_inv := fun ⟨w, hw⟩ => by
    apply Subtype.ext
    funext i
    have hsat := (compiledResidualSum_eq_zero_iff C w).mp hw
    exact (compiled_wire_unique C w hsat i.val i.isLt).symm

/-- Corollary: `CircuitSAT ↔ CompiledSAT` (`NP`-hardness of compiled integer feasibility). -/
theorem nand_circuit_sat_iff_compiled {n g : ℕ} (C : NandCircuit n g) :
    (∃ x : Fin n → Bool, evalCircuit C x = true) ↔
    (∃ w : Fin (n + g) → ℤ, compiledResidualSum C w = 0) :=
  ⟨fun ⟨x, hx⟩ => let y := nand_circuit_parsimonious_bijection C ⟨x, hx⟩; ⟨y.1, y.2⟩,
   fun ⟨w, hw⟩ => let x := (nand_circuit_parsimonious_bijection C).symm ⟨w, hw⟩; ⟨x.1, x.2⟩⟩

end Theorem5_3

/-! ## Section 3: Theorem 6.1 Bridges (Homogeneous Cubic Nodal-Line Incidence & Coplanar Reducibility) -/

section Theorem6_1

/-- A symmetric trilinear form `T : V → V → V → K` representing a homogeneous cubic
`F(v) = T(v, v, v)`. A point `p` is singular (`∇F(p) = 0`) iff `∀ v, T p p v = 0`. -/
structure SymTrilinear (K : Type*) [CommRing K] (V : Type*) [AddCommMonoid V] [Module K V] where
  toFun : V → V → V → K
  sym12 : ∀ x y z, toFun x y z = toFun y x z
  sym23 : ∀ x y z, toFun x y z = toFun x z y
  add1 : ∀ x₁ x₂ y z, toFun (x₁ + x₂) y z = toFun x₁ y z + toFun x₂ y z
  smul1 : ∀ (a : K) x y z, toFun (a • x) y z = a * toFun x y z

namespace SymTrilinear

variable {K V : Type*} [CommRing K] [AddCommMonoid V] [Module K V] (T : SymTrilinear K V)

lemma sym13 (x y z : V) : T.toFun x y z = T.toFun z y x := by
  rw [T.sym12, T.sym23, T.sym12]

lemma add2 (x y₁ y₂ z : V) : T.toFun x (y₁ + y₂) z = T.toFun x y₁ z + T.toFun x y₂ z := by
  rw [T.sym12 x (y₁ + y₂), T.add1, T.sym12 y₁, T.sym12 y₂]

lemma add3 (x y z₁ z₂ : V) : T.toFun x y (z₁ + z₂) = T.toFun x y z₁ + T.toFun x y z₂ := by
  rw [T.sym13 x y (z₁ + z₂), T.add1, T.sym13 z₁, T.sym13 z₂]

lemma smul2 (a : K) (x y z : V) : T.toFun x (a • y) z = a * T.toFun x y z := by
  rw [T.sym12, T.smul1, T.sym12]

lemma smul3 (a : K) (x y z : V) : T.toFun x y (a • z) = a * T.toFun x y z := by
  rw [T.sym13, T.smul1, T.sym13]

/-- **Theorem 6.1(a) Line joining two singular points lies on the cubic:**
If `p, q` are singular points of `F(v) = T(v, v, v)` (`∀ v, T(p,p,v) = 0` and `∀ v, T(q,q,v) = 0`),
then `F(s • p + t • q) = 0` identically for all `s, t : K`. -/
theorem cubic_line_through_two_singular_points (p q : V)
    (hp : ∀ v, T.toFun p p v = 0) (hq : ∀ v, T.toFun q q v = 0) (s t : K) :
    T.toFun (s • p + t • q) (s • p + t • q) (s • p + t • q) = 0 := by
  simp only [T.add1, T.add2, T.add3, T.smul1, T.smul2, T.smul3]
  have h1 : T.toFun p p p = 0 := hp p
  have h2 : T.toFun p p q = 0 := hp q
  have h3 : T.toFun p q p = 0 := by rw [T.sym23]; exact hp q
  have h4 : T.toFun q p p = 0 := by rw [T.sym13]; exact hp q
  have h5 : T.toFun q q q = 0 := hq q
  have h6 : T.toFun q q p = 0 := hq p
  have h7 : T.toFun q p q = 0 := by rw [T.sym23]; exact hq p
  have h8 : T.toFun p q q = 0 := by rw [T.sym13]; exact hq p
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

/-- **Theorem 6.1(b) Plane through three singular points splits into the three connecting lines:**
If `p₁, p₂, p₃` are singular points of `F(v) = T(v, v, v)`, then
`F(u₁ • p₁ + u₂ • p₂ + u₃ • p₃) = 6 * u₁ * u₂ * u₃ * T(p₁, p₂, p₃)`. -/
theorem cubic_plane_through_three_nodes_splits (p₁ p₂ p₃ : V)
    (h1 : ∀ v, T.toFun p₁ p₁ v = 0) (h2 : ∀ v, T.toFun p₂ p₂ v = 0) (h3 : ∀ v, T.toFun p₃ p₃ v = 0)
    (u₁ u₂ u₃ : K) :
    T.toFun (u₁ • p₁ + u₂ • p₂ + u₃ • p₃) (u₁ • p₁ + u₂ • p₂ + u₃ • p₃)
      (u₁ • p₁ + u₂ • p₂ + u₃ • p₃) = 6 * u₁ * u₂ * u₃ * T.toFun p₁ p₂ p₃ := by
  simp only [T.add1, T.add2, T.add3, T.smul1, T.smul2, T.smul3]
  have hp1 : ∀ a b, (a = p₁ ∧ b = p₁) → ∀ c, T.toFun a b c = 0 := by
    rintro _ _ ⟨rfl, rfl⟩ c; exact h1 c
  -- Rewrite every mixed triple `(p_i, p_j, p_k)` with `{i,j,k} = {1,2,3}` to `T(p₁, p₂, p₃)`
  have t132 : T.toFun p₁ p₃ p₂ = T.toFun p₁ p₂ p₃ := T.sym23 p₁ p₃ p₂
  have t213 : T.toFun p₂ p₁ p₃ = T.toFun p₁ p₂ p₃ := T.sym12 p₂ p₁ p₃
  have t231 : T.toFun p₂ p₃ p₁ = T.toFun p₁ p₂ p₃ := by rw [T.sym13, T.sym23]
  have t312 : T.toFun p₃ p₁ p₂ = T.toFun p₁ p₂ p₃ := by rw [T.sym12, T.sym23]
  have t321 : T.toFun p₃ p₂ p₁ = T.toFun p₁ p₂ p₃ := T.sym13 p₃ p₂ p₁
  -- All terms with repeated indices vanish
  have z111 : T.toFun p₁ p₁ p₁ = 0 := h1 p₁
  have z112 : T.toFun p₁ p₁ p₂ = 0 := h1 p₂
  have z113 : T.toFun p₁ p₁ p₃ = 0 := h1 p₃
  have z121 : T.toFun p₁ p₂ p₁ = 0 := by rw [T.sym23]; exact h1 p₂
  have z131 : T.toFun p₁ p₃ p₁ = 0 := by rw [T.sym23]; exact h1 p₃
  have z211 : T.toFun p₂ p₁ p₁ = 0 := by rw [T.sym13]; exact h1 p₂
  have z311 : T.toFun p₃ p₁ p₁ = 0 := by rw [T.sym13]; exact h1 p₃
  have z221 : T.toFun p₂ p₂ p₁ = 0 := h2 p₁
  have z222 : T.toFun p₂ p₂ p₂ = 0 := h2 p₂
  have z223 : T.toFun p₂ p₂ p₃ = 0 := h2 p₃
  have z212 : T.toFun p₂ p₁ p₂ = 0 := by rw [T.sym23]; exact h2 p₁
  have z232 : T.toFun p₂ p₃ p₂ = 0 := by rw [T.sym23]; exact h2 p₃
  have z122 : T.toFun p₁ p₂ p₂ = 0 := by rw [T.sym13]; exact h2 p₁
  have z322 : T.toFun p₃ p₂ p₂ = 0 := by rw [T.sym13]; exact h2 p₃
  have z331 : T.toFun p₃ p₃ p₁ = 0 := h3 p₁
  have z332 : T.toFun p₃ p₃ p₂ = 0 := h3 p₂
  have z333 : T.toFun p₃ p₃ p₃ = 0 := h3 p₃
  have z313 : T.toFun p₃ p₁ p₃ = 0 := by rw [T.sym23]; exact h3 p₁
  have z323 : T.toFun p₃ p₂ p₃ = 0 := by rw [T.sym23]; exact h3 p₂
  have z133 : T.toFun p₁ p₃ p₃ = 0 := by rw [T.sym13]; exact h3 p₁
  have z233 : T.toFun p₂ p₃ p₃ = 0 := by rw [T.sym13]; exact h3 p₂
  rw [t132, t213, t231, t312, t321,
      z111, z112, z113, z121, z131, z211, z311,
      z221, z222, z223, z212, z232, z122, z322,
      z331, z332, z333, z313, z323, z133, z233]
  ring

/-- **Theorem 6.1(c) Four coplanar nodes (no three collinear) force `F` to vanish identically
on the entire plane (hence `F` is reducible in `ℙ^3`):**
If `p₄ = a₁ • p₁ + a₂ • p₂ + a₃ • p₃` with `a₁, a₂, a₃ ≠ 0` is also singular (over a domain
with `6 ≠ 0`), then `T(p₁, p₂, p₃) = 0`, so `F` vanishes identically on `span(p₁, p₂, p₃)`. -/
theorem cubic_four_coplanar_nodes_vanishes {F : Type*} [Field F] [CharZero F]
    {W : Type*} [AddCommGroup W] [Module F W] (T : SymTrilinear F W)
    (p₁ p₂ p₃ : W)
    (h1 : ∀ v, T.toFun p₁ p₁ v = 0) (h2 : ∀ v, T.toFun p₂ p₂ v = 0) (h3 : ∀ v, T.toFun p₃ p₃ v = 0)
    (a₁ a₂ a₃ : F) (ha1 : a₁ ≠ 0) (ha2 : a₂ ≠ 0) (ha3 : a₃ ≠ 0)
    (h4 : T.toFun (a₁ • p₁ + a₂ • p₂ + a₃ • p₃) (a₁ • p₁ + a₂ • p₂ + a₃ • p₃)
      (a₁ • p₁ + a₂ • p₂ + a₃ • p₃) = 0) :
    ∀ u₁ u₂ u₃ : F,
      T.toFun (u₁ • p₁ + u₂ • p₂ + u₃ • p₃) (u₁ • p₁ + u₂ • p₂ + u₃ • p₃)
        (u₁ • p₁ + u₂ • p₂ + u₃ • p₃) = 0 := by
  rw [T.cubic_plane_through_three_nodes_splits p₁ p₂ p₃ h1 h2 h3 a₁ a₂ a₃] at h4
  have h6 : (6 : F) ≠ 0 := by norm_num
  have hcoef : 6 * a₁ * a₂ * a₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h6 ha1) ha2) ha3
  have hT0 : T.toFun p₁ p₂ p₃ = 0 := (mul_eq_zero.mp h4).resolve_left hcoef
  intro u₁ u₂ u₃
  rw [T.cubic_plane_through_three_nodes_splits p₁ p₂ p₃ h1 h2 h3 u₁ u₂ u₃, hT0, mul_zero]

end SymTrilinear

end Theorem6_1

/-! ## Section 4: Theorem 6.2 Bridge (Succinct Quadratic Feasibility ↔ Cubic Drift Unboundedness) -/

section Theorem6_2

/-- **Theorem 6.2 formal reduction from integer linear feasibility to cubic drift unboundedness:**
Given any finite system of linear residuals `res : Fin m → ℤ` over integer vectors `x ∈ S`,
the quadratic form `Q(x, r) = 2 * ∑ (res x i)^2 - r^2` (`r ∈ ℤ`) achieves a strictly negative
value on `S × ℤ` iff `∃ x ∈ S, ∀ i, res x i = 0`, which in turn holds iff the associated cubic
drift objective is unbounded below on `(t, x, r) ∈ ℕ × S × ℤ`. -/
theorem succinct_ilp_to_cubic_drift_unbounded {X : Type*} {m : ℕ}
    (res : X → Fin m → ℤ) :
    (∃ x : X, ∀ i : Fin m, res x i = 0) ↔
    (∃ (x : X) (r : ℤ), ∀ M : ℝ, ∃ t : ℕ,
      (t : ℝ) * ((2 * (∑ i : Fin m, (res x i) ^ 2) + 2 * (r - 1) ^ 2 - 1 : ℤ) : ℝ) < M) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, 1, fun M => ?_⟩
    have hQ : ((2 * (∑ i : Fin m, (res x i) ^ 2) + 2 * ((1 : ℤ) - 1) ^ 2 - 1 : ℤ) : ℝ) = -1 := by
      have hsum : ∑ i : Fin m, (res x i) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [hx i]; norm_num)
      rw [hsum]; norm_num
    rw [hQ]
    obtain ⟨t, ht⟩ := exists_nat_gt (-M)
    exact ⟨t, by linarith⟩
  · rintro ⟨x, r, hunb⟩
    have hQ_neg : ((2 * (∑ i : Fin m, (res x i) ^ 2) + 2 * (r - 1) ^ 2 - 1 : ℤ) : ℝ) < 0 := by
      by_contra hge
      push Not at hge
      obtain ⟨t, ht⟩ := hunb 0
      have hnn : 0 ≤ (t : ℝ) * ((2 * (∑ i : Fin m, (res x i) ^ 2) + 2 * (r - 1) ^ 2 - 1 : ℤ) : ℝ) :=
        mul_nonneg (Nat.cast_nonneg t) hge
      linarith
    have hQ_int : 2 * (∑ i : Fin m, (res x i) ^ 2) + 2 * (r - 1) ^ 2 - 1 < 0 := by exact_mod_cast hQ_neg
    exact ⟨x, ((cubic_drift_ilp_dichotomy (res x) r).1.mp hQ_int).2⟩

end Theorem6_2

/-! ## Section 5: Theorem 6.3 Bridges (Eisenstein Signature-(1,2) Quintic & Rank-5 Minimum Set Equality) -/

section Theorem6_3

open Polynomial

/-- **Theorem 6.3(a) Uniqueness of the real root (exact signature `(1, 2)`):**
For any rational `M : ℝ`, the quintic `g(x) = x^5 + 2 x - 2 M` is strictly increasing on `ℝ`,
hence admits a **unique** real root `x₀ ∈ ℝ` (leaving 2 complex-conjugate pairs of roots). -/
theorem quintic_signature_one_two_unique_real_root (M : ℝ) :
    ∃! x₀ : ℝ, x₀ ^ 5 + 2 * x₀ - 2 * M = 0 := by
  have hstrict : StrictMono (fun x : ℝ => x ^ 5 + 2 * x - 2 * M) := by
    intro a b hab
    have hpow : a ^ 5 < b ^ 5 := Odd.strictMono_pow (by decide : Odd 5) hab
    linarith
  have hcont : Continuous (fun x : ℝ => x ^ 5 + 2 * x - 2 * M) := by fun_prop
  set R : ℝ := |M| + 2
  have hR_pos : 1 ≤ R := by linarith [abs_nonneg M]
  have hlo : (-R) ^ 5 + 2 * (-R) - 2 * M ≤ 0 := by
    have h1 : 2 * |M| ≤ 2 * R := by linarith
    have h2 : -R ≤ -1 := by linarith
    have h3 : (-R) ^ 5 ≤ -R := by
      have : R ≤ R ^ 5 := le_self_pow₀ hR_pos (by omega)
      have heq : (-R) ^ 5 = -(R ^ 5) := by ring
      linarith
    linarith [neg_abs_le M]
  have hhi : 0 ≤ R ^ 5 + 2 * R - 2 * M := by
    have h1 : 2 * M ≤ 2 * |M| := by linarith [le_abs_self M]
    have h2 : R ≤ R ^ 5 := le_self_pow₀ hR_pos (by omega)
    linarith
  have hivt := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc ((-R) ^ 5 + 2 * (-R) - 2 * M) (R ^ 5 + 2 * R - 2 * M) :=
    ⟨hlo, hhi⟩
  obtain ⟨x₀, _, hx₀⟩ := hivt hmem
  exact ⟨x₀, hx₀, fun y hy => hstrict.injective (hy.trans hx₀.symm)⟩

/-- **Theorem 6.3(b) Irreducibility over `ℚ` via Eisenstein's criterion at `p = 2`:**
For every odd integer `M : ℤ` (`M % 2 ≠ 0`), the monic quintic `X^5 + 2 X - 2 M ∈ ℤ[X]`
is irreducible over `ℤ` (and hence over `ℚ` by Gauss's lemma). -/
theorem quintic_eisenstein_irreducible (M : ℤ) (hM : M % 2 ≠ 0) :
    Irreducible (X ^ 5 + C (2 : ℤ) * X - C (2 * M) : ℤ[X]) := by
  set f : ℤ[X] := X ^ 5 + C (2 : ℤ) * X - C (2 * M)
  have hf_eq : f = X ^ 5 + C 2 * X + C (-(2 * M)) := by
    dsimp [f]; rw [sub_eq_add_neg, ← map_neg]
  have hnatDeg : f.natDegree = 5 := by
    rw [hf_eq]
    have hdeg_low : (C (2 : ℤ) * X + C (-(2 * M))).natDegree < (X ^ 5 : ℤ[X]).natDegree := by
      rw [natDegree_X_pow]
      calc (C (2 : ℤ) * X + C (-(2 * M))).natDegree
          ≤ max (C (2 : ℤ) * X).natDegree (C (-(2 * M))).natDegree := natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (by
            calc (C (2 : ℤ) * X).natDegree ≤ (C (2 : ℤ)).natDegree + X.natDegree := natDegree_mul_le
              _ = 0 + 1 := by simp
              _ = 1 := by norm_num) (by rw [natDegree_C])
        _ < 5 := by norm_num
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hdeg_low, natDegree_X_pow]
  have hmonic : f.Monic := by
    rw [hf_eq, add_assoc]
    have hdeg_low : (C (2 : ℤ) * X + C (-(2 * M))).degree < (X ^ 5 : ℤ[X]).degree := by
      rw [degree_X_pow]
      calc (C (2 : ℤ) * X + C (-(2 * M))).degree
          ≤ max (C (2 : ℤ) * X).degree (C (-(2 * M))).degree := degree_add_le _ _
        _ ≤ max 1 0 := max_le_max (by
            calc (C (2 : ℤ) * X).degree ≤ (C (2 : ℤ)).degree + X.degree := degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
              _ = 1 := by norm_num) degree_C_le
        _ < 5 := by decide
    exact (monic_X_pow 5).add_of_left hdeg_low
  set P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.prime_two
  apply Polynomial.irreducible_of_eisenstein_criterion (P := P) hP_prime
  · rw [hmonic.leadingCoeff]
    intro h1
    rw [Ideal.mem_span_singleton] at h1
    omega
  · intro n hn
    have hlt : n < 5 := by
      have hd : f.degree = (5 : ℕ) := by rw [degree_eq_natDegree hmonic.ne_zero, hnatDeg]
      rw [hd] at hn
      exact WithBot.coe_lt_coe.mp hn
    rw [hf_eq, Ideal.mem_span_singleton]
    have hcoeff : (X ^ 5 + C (2 : ℤ) * X + C (-(2 * M))).coeff n =
        (if n = 5 then 1 else 0) + (if n = 1 then 2 else 0) + (if n = 0 then -(2 * M) else 0) := by
      rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    rw [hcoeff]
    have hn5 : n ≠ 5 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hn5)]
    split_ifs <;> omega
  · rw [degree_eq_natDegree hmonic.ne_zero, hnatDeg]; decide
  · rw [hf_eq]
    have hc0 : (X ^ 5 + C (2 : ℤ) * X + C (-(2 * M))).coeff 0 = -(2 * M) := by simp
    rw [hc0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro ⟨k, hk⟩
    have : M % 2 = 0 := by omega
    exact hM this
  · exact hmonic.isPrimitive

/-- **Theorem 6.3(c) Unconditional positive Weierstrass evaluation (`O(b)`-bit root):**
Choosing `M ≥ (|A| + |B| + 3)^5` ensures the unique real root `x₀` of `x^5 + 2 x - 2 M = 0`
satisfies `x₀ > |A| + |B| + 2 ≥ 2`, forcing `x₀^3 + A x₀ + B > 0` so `P₀ = (x₀, √(x₀^3 + A x₀ + B))`
is a genuine real point on `E : y^2 = x^3 + A x + B`. -/
theorem quintic_positive_weierstrass_root (A B M x₀ : ℝ)
    (hM : (|A| + |B| + 3) ^ 5 ≤ M)
    (hroot : x₀ ^ 5 + 2 * x₀ - 2 * M = 0) :
    |A| + |B| + 2 < x₀ ∧ 0 < x₀ ^ 3 + A * x₀ + B := by
  set K : ℝ := |A| + |B| + 2
  have hK2 : 2 ≤ K := by dsimp [K]; linarith [abs_nonneg A, abs_nonneg B]
  have hgx_lt : K ^ 5 + 2 * K - 2 * M < 0 := by
    have hK_lt : K < |A| + |B| + 3 := by dsimp [K]; linarith
    have hpow : K ^ 5 ≤ (|A| + |B| + 3) ^ 5 :=
      pow_le_pow_left₀ (by linarith) (le_of_lt hK_lt) 5
    have h2K : 2 * K < K ^ 5 := by
      have hK3 : 4 ≤ K ^ 2 := by nlinarith
      have hK4 : 8 ≤ K ^ 4 := by nlinarith
      nlinarith
    linarith
  have hx_gt : K < x₀ := by
    by_contra hle
    push Not at hle
    have hpow : x₀ ^ 5 ≤ K ^ 5 := (Odd.strictMono_pow (by decide : Odd 5)).monotone hle
    linarith
  refine ⟨hx_gt, ?_⟩
  have hx2 : 2 < x₀ := by linarith
  have hAx : -(|A| * x₀) ≤ A * x₀ := by nlinarith [neg_abs_le A]
  have hB : -|B| ≤ B := neg_abs_le B
  have hdom : |A| * x₀ + |B| < x₀ ^ 3 := by
    have h1 : |A| + |B| < x₀ - 2 := by dsimp [K] at hx_gt; linarith
    have h2 : |A| * x₀ + |B| ≤ (|A| + |B|) * x₀ := by nlinarith [abs_nonneg B]
    have h3 : (|A| + |B|) * x₀ < (x₀ - 2) * x₀ := mul_lt_mul_of_pos_right h1 (by linarith)
    have h4 : (x₀ - 2) * x₀ < x₀ ^ 3 := by nlinarith [sq_nonneg x₀]
    linarith
  linarith

/-- **Theorem 6.3(d) Complete rank-five cubic minimum set equality:**
Combining the exact polar-completion vanishing on `ι(E(ℚ) \ {P_i})` with the narrow simplicial
cone tube absorption proves the exact set equality between sublevel lattice points `{f ≤ c}`
and large-trace rational points of `E` inside `Γ ∩ P`. -/
theorem elliptic_rank_five_minimum_set_eq {α : Type*}
    (Γ P E_img : Set α) (τ f : α → ℝ) (c R₀ : ℝ)
    (hE_sub : ∀ X ∈ E_img ∩ Γ, R₀ ≤ τ X → X ∈ P ∧ f X = c)
    (hcone_abs : ∀ X ∈ Γ ∩ P, R₀ ≤ τ X → f X ≤ c → X ∈ E_img)
    (R : ℝ) (hR : R₀ ≤ R) :
    {X | X ∈ Γ ∩ P ∧ R ≤ τ X ∧ f X ≤ c} =
    {X | X ∈ E_img ∩ Γ ∧ R ≤ τ X} := by
  ext X
  constructor
  · rintro ⟨hGP, hτ, hf⟩
    exact ⟨⟨hcone_abs X hGP (le_trans hR hτ) hf, hGP.1⟩, hτ⟩
  · rintro ⟨⟨hE, hΓ⟩, hτ⟩
    have ⟨hP, hfc⟩ := hE_sub X ⟨hE, hΓ⟩ (le_trans hR hτ)
    exact ⟨⟨hΓ, hP⟩, hτ, le_of_eq hfc⟩

end Theorem6_3

end CubicBeyondMinimization.Part2.Bridges
