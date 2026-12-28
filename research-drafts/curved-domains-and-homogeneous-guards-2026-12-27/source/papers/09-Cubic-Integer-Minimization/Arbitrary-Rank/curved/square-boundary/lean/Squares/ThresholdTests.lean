import Squares.Decision

/-! Compiler checks for a moving minimizer and for a rank change at zero.
The universal proof is in Decision. No native decision axiom is used. -/
namespace Squares.One.Search.Tests
open Squares.One.Search Curve
def square : Family (Fin 1) :=
  ⟨fun _ _ => k 1,fun _ => -var,var*var+(var-k 2)*(var-k 2)+k 4,fun _ _ _ => rfl⟩
#guard !(@decide _ (square.threshold 3))
#guard @decide _ (square.threshold 4)
def singular : Family (Fin 2) :=
  ⟨fun i j => if i.val+j.val=0 then var else k 0,fun _ => k 0,k 8,by intros; simp [Nat.add_comm]⟩
#guard !(@decide _ (singular.threshold 7))
#guard @decide _ (singular.threshold 8)
end Squares.One.Search.Tests
