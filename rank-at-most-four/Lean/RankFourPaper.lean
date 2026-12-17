import CubicRankFourOptimizer
import CubicRankFourThreshold

/-! End statements for the standalone rank-four paper, in its input coordinates. -/
namespace RankFourPaper
open EndToEndManuscriptVerification CubicPolyhedra
open CubicRankFourOptimizer CubicRankFourBinaryVerifier

attribute [local irreducible] solveRankFour coeffsToObjective coeffsToMvPolynomial
  CubicRawWitnessBudget.inputBits verify

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
variable (c : PolyCoeffs n) (t : ℚ)

abbrev feasible (x : Fin n → ℤ) := realPoint x ∈ realPolyhedron A b
noncomputable abbrev value (x : Fin n → ℤ) := evalIntReal (coeffsToMvPolynomial c) x

theorem optimizer_correct (rank : recessionRank A ≤ 4) (degree : ValidCubicCoeffs c) :
    match solveRankFour A b c with
    | .empty => ∀ x, ¬ feasible A b x
    | .unbounded => ∀ B : ℝ, ∃ x, feasible A b x ∧ value c x < B
    | .minimum x => feasible A b x ∧ ∀ y, feasible A b y → value c x ≤ value c y :=
  solveRankFour_correct A b c rank degree

def threshold : Bool :=
  match solveRankFour A b c with
  | .empty => false
  | .unbounded => true
  | .minimum x => decide (evaluate (coeffsToObjective c) x ≤ t)

theorem threshold_correct (rank : recessionRank A ≤ 4) (degree : ValidCubicCoeffs c) :
    threshold A b c t = true ↔ ∃ x, feasible A b x ∧ value c x ≤ (t : ℝ) := by
  have h := optimizer_correct A b c rank degree
  unfold threshold
  cases e : solveRankFour A b c with
  | empty =>
    rw [e] at h
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨x, hx, _⟩
    exact h x hx
  | unbounded =>
    rw [e] at h
    obtain ⟨x, hx, hlt⟩ := h (t : ℝ)
    exact ⟨fun _ => ⟨x, hx, hlt.le⟩, fun _ => rfl⟩
  | minimum x =>
    rw [e] at h
    rw [decide_eq_true_eq]
    have eqv : evaluate (coeffsToObjective c) x ≤ t ↔ value c x ≤ (t : ℝ) := by
      rw [value, evalIntReal_eq_cast, coeffsToObjective_eval c degree]
      exact Rat.cast_le.symm
    exact eqv.trans ⟨fun v => ⟨x, h.1, v⟩,
      fun ⟨y, hy, v⟩ => (h.2 y hy).trans v⟩

def strictlyPositive : Bool := !(threshold A b c 0)

theorem strictlyPositive_correct (rank : recessionRank A ≤ 4) (degree : ValidCubicCoeffs c) :
    strictlyPositive A b c = true ↔ ∀ x, feasible A b x → 0 < value c x := by
  have h := threshold_correct A b c 0 rank degree
  simp only [Rat.cast_zero] at h
  change (!threshold A b c 0) = true ↔ _
  rw [Bool.not_eq_true']
  constructor
  · intro hf x hx
    by_contra! hn
    have ht := h.mpr ⟨x, hx, hn⟩
    simp [hf] at ht
  · intro hp
    cases e : threshold A b c 0 with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hn⟩ := h.mp e
      exact (not_le_of_gt (hp x hx) hn).elim

theorem threshold_certificates :
    ∃ S G : Polynomial ℕ, ∀ {m n : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : PolyCoeffs n) (t : ℚ),
      recessionRank A ≤ 4 → ValidCubicCoeffs c →
      let P := matrixInequalities A b
      let f := coeffsToObjective c
      let L := CubicRawWitnessBudget.inputBits P f t
      ((∃ x, feasible A b x ∧ value c x ≤ (t : ℝ)) ↔
        ∃ z : Certificate P L, (verify P f t z).1 = true) ∧
      ∀ z : Certificate P L, size P L z ≤ S.eval L ∧ (verify P f t z).2 ≤ G.eval L := by
  obtain ⟨S, G, valid⟩ := CubicRankFourThreshold.rankFour_threshold_in_NP
  refine ⟨S, G, ?_⟩
  intro m n A b c t hr hc
  have hr' := (recessionRank_eq_rank A b).symm.trans_le hr
  obtain ⟨iff', bounds⟩ := valid (matrixInequalities A b) (coeffsToObjective c) t hr'
  refine ⟨?_, bounds⟩
  apply Iff.trans _ iff'
  apply exists_congr
  intro x
  apply and_congr (lattice_mem_iff_inPoly A b x)
  rw [value, evalIntReal_eq_cast, coeffsToObjective_eval c hc]
  exact Rat.cast_le

/-- Adjoining a nonnegative cubic coordinate preserves every threshold. -/
theorem threshold_padding (g : (Fin 3 → ℕ) → ℚ) (t : ℚ) :
    (∃ x, g x ≤ t) ↔ ∃ (x : Fin 3 → ℕ) (h : ℕ), g x + (h : ℚ)^3 ≤ t := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, 0, by simpa using hx⟩
  · rintro ⟨x, h, hx⟩
    have hn : 0 ≤ (h : ℚ)^3 := by positivity
    exact ⟨x, (le_add_of_nonneg_right hn).trans hx⟩

namespace Example
abbrev Triple := ℤ × ℤ × ℤ
def norm (v : Triple) : ℤ :=
  v.1^3 + 2*v.2.1^3 + 4*v.2.2^3 - 6*v.1*v.2.1*v.2.2
def step (v : Triple) : Triple :=
  (v.1 + 2*v.2.1 + 2*v.2.2, v.1 + v.2.1 + 2*v.2.2, v.1 + v.2.1 + v.2.2)
def orbit : ℕ → Triple
  | 0 => (1,1,1)
  | k+1 => step (orbit k)

theorem norm_step (v : Triple) : norm (step v) = norm v := by
  dsimp [step, norm]
  ring

theorem orbit_spec (k : ℕ) :
    norm (orbit k) = 1 ∧ (k : ℤ)+1 ≤ (orbit k).1 ∧
    1 ≤ (orbit k).2.1 ∧ 1 ≤ (orbit k).2.2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [orbit, norm_step]
    refine ⟨ih.1, ?_⟩
    simp only [step, Nat.cast_succ]
    obtain ⟨_, h₁, h₂, h₃⟩ := ih
    omega

theorem slice_one (k : ℕ) : norm (orbit k) + 1 - (orbit k).1 ≤ 1 - (k : ℤ) := by
  obtain ⟨h, h', _⟩ := orbit_spec k
  omega
end Example
end RankFourPaper
