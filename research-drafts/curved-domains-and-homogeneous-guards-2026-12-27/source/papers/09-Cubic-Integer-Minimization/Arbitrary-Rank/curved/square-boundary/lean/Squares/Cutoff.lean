import Squares.Covers

/-! A finite certificate for coordinate bounds. Each exterior halfspace
is parametrized by one nonnegative integer and unrestricted integers.
The unused free coordinate causes no problem for a non-strict test. -/

namespace Squares.One.Search
open Cubic
variable {J : Type} [Fintype J] [DecidableEq J]

def extreme (L : ℕ) (neg : Bool) (x : ℤ) : ℤ :=
  if neg then -(L+1+x) else L+1+x

def outside (j : J) (L : ℕ) (neg : Bool) : Route (Var J) J :=
  Route.ofAdd (fun z i => if i = j then extreme L neg (z .x) else z (.free i)) (by
    intro z w
    funext i
    by_cases e : i = j <;> cases neg <;> simp [e,extreme] <;> ring)

def Clamped (q : Cost J) (j : J) (L : ℕ) :=
  ∀ z, q z ≤ 0 → |z j| ≤ (L : ℤ)

theorem cutoff_iff (q : Cost J) (j : J) (L : ℕ) :
    (∀ neg, Nice false (halfSet J) (q.after (outside j L neg) - Cost.const 1).run) ↔
      Clamped q j L := by
  simp only [Nice, Bool.false_eq_true,false_implies,and_true,Cost.sub_run,Cost.const_run,sub_nonneg]
  constructor
  · intro h z hz
    have bad (neg : Bool) (x : ℤ) (hx : 0 ≤ x) (e : extreme L neg x = z j) : False := by
      have hh := h neg (join x 0 z) ⟨hx,rfl⟩
      have eq : outside j L neg (join x 0 z) = z := by
        funext i
        by_cases u : i = j <;> simp [outside,Route.ofAdd,join,u,e]
      change 1 ≤ q (outside j L neg (join x 0 z)) at hh
      rw [eq] at hh
      omega
    rw [abs_le]
    constructor
    · by_contra! t
      exact bad true (-z j - L - 1) (by omega) (by simp [extreme])
    by_contra! t
    exact bad false (z j - L - 1) (by omega) (by simp [extreme])
  intro h neg w hw
  by_contra! t
  have ne := abs_le.mp (h (outside j L neg w) (Int.lt_add_one_iff.mp t))
  have low : 0 ≤ w .x := hw.1
  cases neg <;> simp [outside,Route.ofAdd,extreme] at ne <;> omega

def clamp (q : Cost J) (j : J) (L : ℕ) : Seek (Clamped q j L) :=
  (Seek.all fun neg => (Plan.half J).test
    (q.after (outside j L neg) - Cost.const 1) false).iff (cutoff_iff q j L)

end Squares.One.Search
