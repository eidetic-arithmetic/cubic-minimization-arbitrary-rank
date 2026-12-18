import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardSocket

/-! Every large modulus in the local relations is compiled as a scaling request. -/

set_option autoImplicit false
namespace CubicMin.Hard



open Trip

variable {ι : Type}

def byMod (j : ℕ) (a b : Linear ι) : Request ι := ⟨j+1, .times 4 a, b⟩

theorem exact_byMod (j : ℕ) (a b : Linear ι) (x : ι → ℤ) :
    (byMod j a b).exactAt x ↔ b.read (atOne x) = modulus j * a.read (atOne x) := by
  simp only [Request.exactAt, byMod, Text.read_times, modulus_eq, big_succ]
  rw [← mul_assoc, mul_comm (big j ^ 2 : ℤ)]

namespace Socket

def orders (j : ℕ) (p : Pin → ι) (z : Linear ι) : Line → Request ι
  | .a => byMod j (lin (p .wa)) (lin (p .ua) - lit 1)
  | .b => byMod j (lin (p .wb)) (lin (p .ub))
  | .c => byMod j (lin (p .wc)) (lin (p .uc))
  | .residue => byMod j (lin (p .q)) (lin (p .wc) - z)
  | .trace => byMod j (lin (p .t)) (Text.times (-3) (lin (p .wa)) - Text.times 2 (lin (p .wc)))

theorem exact_orders (j : ℕ) (p : Pin → ι) (z : Linear ι) (x : ι → ℤ) :
    (∀ l, (orders j p z l).exactAt x) ↔
      links j (z.read (atOne x)) (fun i => x (p i)) := by
  have e :
      (∀ l, (orders j p z l).exactAt x) ↔
      (orders j p z .a).exactAt x ∧ (orders j p z .b).exactAt x ∧
      (orders j p z .c).exactAt x ∧ (orders j p z .residue).exactAt x ∧
      (orders j p z .trace).exactAt x := by
    refine ⟨fun h => ⟨h _,h _,h _,h _,h _⟩, ?_⟩
    rintro ⟨ha,hb,hc,hd,he⟩ l
    cases l <;> assumption
  rw [e]
  simp only [orders, exact_byMod, read_lin, read_lit, Text.read_sub, Text.read_times,
    links, u, wire, tr, scale, Trip.mk.injEq]
  omega

theorem orders_bound (j : ℕ) (p : Pin → ι) (z : Linear ι) (hz : z.mass ≤ 2) (l : Line) :
    (orders j p z l).depth = j+1 ∧ (orders j p z l).src.mass ≤ 4 ∧
      (orders j p z l).dst.mass ≤ 5 := by
  cases l <;> simp [orders, byMod, lit, lin]
  omega

end Socket

end CubicMin.Hard
