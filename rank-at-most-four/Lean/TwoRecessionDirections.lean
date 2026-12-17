import BinaryCubicOptimizer
import RankTwoOrthantTransport

/-! Theorem 1.1 for every rational cubic on a rational H-polyhedron of
recession rank at most two, independent of the ambient dimension. -/
namespace TwoRecessionDirections
open CubicPolyhedra RationalProjection IntegerLineOptimizer

def solve {n : ℕ} (f : Objective n) (A : List (Inequality n)) :=
  RankTwoOrthantTransport.solve (RankTwoOrthantTransport.fromPairs BinaryCubicOptimizer.solve) f A

theorem solve_correct {n : ℕ} (f : Objective n) (A : List (Inequality n))
    (hr : OneRecessionDirection.rank A≤2) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A) :=
  RankTwoOrthantTransport.solve_pairs_correct _ BinaryCubicOptimizer.solve_correct f A hr

def checkedSolve {n : ℕ} (f : Objective n) (A : List (Inequality n)) :=
  RankTwoOrthantTransport.checkedSolve BinaryCubicOptimizer.solve f A

theorem checkedSolve_sound {n : ℕ} (f : Objective n) (A : List (Inequality n)) {a}
    (h : checkedSolve f A=some a) : Correct (evaluate f) (fun x => inPoly A (rational x)) a :=
  RankTwoOrthantTransport.checkedSolve_sound _ BinaryCubicOptimizer.solve_correct f A h

theorem checkedSolve_complete {n : ℕ} (f : Objective n) (A : List (Inequality n))
    (hr : OneRecessionDirection.rank A≤2) : checkedSolve f A=some (solve f A) :=
  RankTwoOrthantTransport.checkedSolve_complete _ f A hr

def strictlyPositive {n : ℕ} (f : Objective n) (A : List (Inequality n)) : Bool :=
  match solve f A with
  | .empty => true
  | .unbounded => false
  | .minimum x => decide (0<evaluate f x)

theorem strictlyPositive_correct {n : ℕ} (f : Objective n) (A : List (Inequality n)) (hr : OneRecessionDirection.rank A≤2) :
    strictlyPositive f A=true ↔ ∀ x : Point n, inPoly A (rational x) → 0<evaluate f x := by
  have h := solve_correct f A hr
  cases he : solve f A with
  | empty =>
    rw [he] at h
    exact ⟨fun _ x hx => False.elim (h x hx),fun _ => by simp [strictlyPositive,he]⟩
  | unbounded =>
    rw [he] at h
    obtain ⟨x,hx,hn⟩ := h 0
    simp only [strictlyPositive,he,Bool.false_eq_true,false_iff]
    exact fun hall => (not_lt_of_ge hn.le) (hall x hx)
  | minimum x =>
    rw [he] at h
    simp only [strictlyPositive,he,decide_eq_true_eq]
    exact ⟨fun hp y hy => hp.trans_le (h.2 y hy),fun all => all _ h.1⟩

end TwoRecessionDirections
