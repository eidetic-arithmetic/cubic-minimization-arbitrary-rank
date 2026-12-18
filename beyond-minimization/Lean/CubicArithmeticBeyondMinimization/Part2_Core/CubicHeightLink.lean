import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightSecond

/-! The congruence between successive first-field triples is equivalent to a period on their gap. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard CubicMin.Hard.Trip


def shift (x : Trip) (H : ℤ) (w : Trip) : Trip :=
  ⟨x.a+H*w.a, x.b+H*w.b, x.c+H*w.c⟩

def linked (j : ℕ) (x y : Trip) : Prop := ∃ w, y = shift x (dyad j) w

theorem linked_step (j : ℕ) (x y : Trip) :
    linked j (step x) (step y) ↔ linked j x y := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨⟨w.b-w.a,w.c,w.a⟩, ?_⟩
    simp only [shift,step,Trip.mk.injEq] at hw
    ext <;> simp only [shift] <;> linarith
  · rintro ⟨w,rfl⟩
    exact ⟨step w, by ext <;> simp only [shift,step]; ring⟩

theorem linked_power (j n k : ℕ) :
    linked j (power n) (power (n+k)) ↔ period j ∣ k := by
  induction n with
  | zero =>
    rw [zero_add,power]
    have e : ∀ w, shift one (dyad j) w = scale (dyad j) w := by
      intro w
      ext <;> simp [shift,one,scale]
    constructor
    · rintro ⟨w,h⟩
      exact exact_period k j w (h.trans (e w))
    · rintro ⟨a,ha⟩
      obtain ⟨v,hv,_⟩ := generator j
      obtain ⟨w,hw,_⟩ := step_scale a j v hv
      exact ⟨w, by rw [ha,mul_comm,hw,e]⟩
  | succ n ih => rw [Nat.succ_add,power,power,linked_step,ih]

end CubicMin.Height
