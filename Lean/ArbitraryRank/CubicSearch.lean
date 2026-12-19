import CubicInput

/-!
# From exclusion on bounded-below instances to all three output cases

The algorithm only needs a stream of sound negative tests. For a finite
minimum, the test is run at the predecessor of a trial numerator. The
empty-set test uses the zero objective. Both tests are dovetailed with
the point search.
-/

set_option autoImplicit false

namespace CubicMin

/-- The established all-dimensional escape decision is a separate input. -/
structure EscapeTest where
  run : {n : ℕ} → Input n → Bool
  spec : ∀ {n : ℕ} (p : Input n), run p = true ↔ p.escapes

/-- A stage returning false makes no assertion. -/
structure NegativeTests where
  run : {n : ℕ} → Input n → ℤ → ℕ → Bool
  spec : ∀ {n : ℕ} (p : Input n), p.bounded → ∀ z,
    (∃ k, run p z k = true) ↔ ¬p.reaches z

namespace Search

variable {n : ℕ} (D : NegativeTests) (p : Input n)

def point (m : ℕ) : Vec n :=
  (Encodable.decode (α := Vec n) m).getD (fun _ => 0)

theorem point_encode (x : Vec n) : point (Encodable.encode x) = x := by
  simp [point, Encodable.encodek]

def step (m k : ℕ) : Option (Verdict n) :=
  let x : Vec n := point m
  if D.run p.flat 0 k then some .empty
  else if p.feasibleB x && D.run p (p.numerator x - 1) k then some (.optimal x (p.value x))
  else none

theorem step_sound (hb : p.bounded) {m k : ℕ} {r : Verdict n}
    (hr : step D p m k = some r) : p.correct r := by
  unfold step at hr
  dsimp only at hr
  split at hr
  · rename_i he
    cases hr
    exact fun h => ((D.spec _ p.flat_bounded 0).mp ⟨_, he⟩) (p.flat_reaches.mpr h)
  · split at hr
    · rename_i ha
      obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp ha
      cases hr
      exact ⟨(p.best_iff _).mpr ⟨(p.feasibleB_iff _).mp hx,
        (D.spec p hb _).mp ⟨_, hy⟩⟩, rfl⟩
    · contradiction

theorem step_complete (hb : p.bounded) : ∃ m k, (step D p m k).isSome = true := by
  by_cases h : ∃ x, p.feasible x
  · obtain ⟨x, hx⟩ := p.attained hb h
    obtain ⟨a, b⟩ := (p.best_iff x).mp hx
    obtain ⟨k, hk⟩ := (D.spec p hb _).mpr b
    refine ⟨Encodable.encode x, k, ?_⟩
    simp [step, point_encode, (p.feasibleB_iff x).mpr a, hk]
    split <;> rfl
  · obtain ⟨k, hk⟩ := (D.spec _ p.flat_bounded _).mpr (mt p.flat_reaches.mp h)
    exact ⟨0, k, by simp [step, hk]⟩

def trial (t : ℕ) : Option (Verdict n) :=
  step D p t.unpair.1 t.unpair.2

theorem trial_complete (hb : p.bounded) : ∃ t, (trial D p t).isSome = true := by
  obtain ⟨m, k, h⟩ := step_complete D p hb
  exact ⟨Nat.pair m k, by simpa [trial] using h⟩

def finish (hb : p.bounded) : Verdict n :=
  (trial D p (Nat.find (trial_complete D p hb))).getD .empty

theorem finish_correct (hb : p.bounded) : p.correct (finish D p hb) := by
  have h := Nat.find_spec (trial_complete D p hb)
  unfold finish
  cases ht : trial D p (Nat.find (trial_complete D p hb)) with
  | none => rw [ht] at h; contradiction
  | some r => exact step_sound D p hb ht

end Search

def optimize (E : EscapeTest) (D : NegativeTests) {n : ℕ} (p : Input n) : Verdict n :=
  if h : E.run p = true then .unbounded
  else Search.finish D p (by
    by_contra hb
    exact h ((E.spec p).mpr (p.escapes_iff.mpr hb)))

theorem optimize_correct (E : EscapeTest) (D : NegativeTests) {n : ℕ} (p : Input n) :
    p.correct (optimize E D p) := by
  unfold optimize
  split
  · exact (E.spec p).mp (by assumption)
  · exact Search.finish_correct _ _ _

#print axioms optimize_correct
end CubicMin
