import Squares.Curve

/-!
A table of forward differences uses d+1 calls of the evaluator instead
of expanding a full binary tree. The table is compared with the defining
recursion before use in the sign certificates.
-/
namespace Squares.One.Search

def samples : ℕ → (ℤ → ℤ) → ℤ → List ℤ
  | 0,f,x => [f x]
  | d+1,f,x => f x :: samples d f (x+1)

def advance : List ℤ → List ℤ
  | a :: b :: l => (b-a) :: advance (b :: l)
  | _ => []

theorem advance_samples (f : ℤ → ℤ) (d : ℕ) (x : ℤ) :
    advance (samples (d+1) f x) = samples d (fun i => f (i+1) - f i) x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    change (f (x+1) - f x) :: advance (samples (d+1) f (x+1)) = _
    rw [ih]
    rfl

def scan : ℕ → List ℤ → Bool
  | 0,l => decide (0 ≤ l.headD 0)
  | d+1,l => decide (0 ≤ l.headD 0) && scan d (advance l)

def table (d : ℕ) (f : ℤ → ℤ) (x : ℤ) := scan d (samples d f x)

theorem table_step (f : ℤ → ℤ) (d : ℕ) (x : ℤ) :
    table (d+1) f x = (decide (0 ≤ f x) && table d (fun i => f (i+1) - f i) x) := by
  rw [table,table,scan,advance_samples]
  rfl

end Squares.One.Search
