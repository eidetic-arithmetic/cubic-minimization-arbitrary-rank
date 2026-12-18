import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightPlan
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightExtend

/-! Iteration from the initial square through H^45 at unchanged coefficient size. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


theorem Plan.enlarge {R : Roots} {H m n : ℕ} (P : Plan R H m n) :
    ∃ c : Coeff (H^31) (H^12), (∃ i, c i ≠ 0) ∧ (∀ i, |(c i:ℝ)| ≤ exp ((H:ℝ)^35)) ∧
      ∀ p < H^45, ∀ q < H^45, value R m n c p q = 0 := by
  obtain ⟨c,hc,hb,hseed⟩ := P.seed
  refine ⟨c,hc,hb,?_⟩
  have hi (D : ℕ) (hD : D ≤ H^45) : ∀ p < D, ∀ q < D, value R m n c p q = 0 := by
    induction D with
    | zero => intro p hp; omega
    | succ D ih =>
      intro p hp q hq
      rcases lt_or_ge D (H^20) with h|h
      · exact hseed p (by omega) q (by omega)
      · have hle : D ≤ H^45 := by omega
        exact (P.scale h hle).extend_grid c hb (ih hle) p q (by omega) (by omega)
  exact hi _ le_rfl

end CubicMin.Height
