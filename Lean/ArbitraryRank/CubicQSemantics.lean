import CubicQBlock
import CubicDialect

/-! The standard part of a code denotes a total graph. The second part records the syntax for the semantics on nonstandard assignments. No operation on hyperreals occurs in the numerical program. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Hyperreal ArchimedeanClass
variable {A B C : Zone}

def env (v : Input) : Machine.Env := fun k i => ↑(v (Nat.pair k i))
def flatten (w : Machine.Env) (i : ℕ) := stdPart (w i.unpair.1 i.unpair.2)
def standard (w : Machine.Env) := ∀ k i, Std (w k i)

theorem env_ok (v) : standard (env v) := fun _ _ => Std.real _
@[simp] theorem env_flatten {w} (h : standard w) : env (flatten w) = w := by
  funext k i
  simp only [env,flatten,Nat.unpair_pair]
  exact h k i
@[simp] theorem flatten_env (v) : flatten (env v) = v := by
  funext i
  simp [flatten,env]
@[simp] theorem env_zero : env 0 = 0 := by funext k i;simp [env]

def shift (w : Machine.Env) : Machine.Env := fun k => w (k+1)
theorem shift_env (v) : shift (env v) = env (tail v) := by
  funext k i
  simp [env,shift,tail]

def row (n : ℕ) (x : Input) : Space (Fin n) := fun i => ↑(x i.val)
theorem row_std (n x) : StdV (row n x) := fun _ => Std.real _
theorem row_all {n} {y : Space (Fin n)} (h : StdV y) : ∃ x, row n x = y := by
  refine ⟨fun i => if hi : i < n then stdPart (y ⟨i,hi⟩) else 0,?_⟩
  funext i
  simp only [row,dite_eq_left i.isLt]
  exact h i

theorem insert_env (n x v) : Machine.push (row n x) (env v) = env (insert n x v) := by
  funext k i
  cases k with
  | zero =>
    by_cases hi : i < n <;> simp [Machine.push,env,insert,hi,row]
  | succ k => simp [Machine.push,env,insert]

abbrev Term := Machine.Env → ℝ*

def operate (i : ℕ) (u a b : Term) (w : Machine.Env) : ℕ → ℝ*
  | 0 => ↑(number i)
  | 1 => (i:ℝ*)
  | 2 => w 0 i
  | 3 => u (shift w)
  | 4 => a w + b w
  | 5 => a w - b w
  | 6 => a w * b w
  | 7 => (u w)⁻¹
  | 8 => bit (0 < u w)
  | _ => bit (∀ y : Space (Fin i.unpair.1), StdV y → b (Machine.push y w) = 1)

def args (r : ℕ) := r.unpair.2.unpair.2
theorem args_le (r) : args r ≤ r :=
  (Nat.unpair_right_le _).trans (Nat.unpair_right_le _)

noncomputable def value : ℕ → Term
  | 0 => fun w => ↑(realVal 0 (flatten w))
  | r+1 => fun w =>
    if standard w then ↑(realVal (r+1) (flatten w))
    else operate (args r) (value (args r)) (value (args r).unpair.1)
      (value (args r).unpair.2) w r.unpair.2.unpair.1
termination_by z => z
decreasing_by
  · exact Nat.lt_succ_of_le (args_le _)
  · exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (args_le _))
  · exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (args_le _))

theorem value_env (z v) : value z (env v) = ↑(realVal z v) := by
  cases z <;> rw [value] <;> simp [env_ok]

def run (t i : ℕ) (w : Machine.Env) :=
  operate i (value i) (value i.unpair.1) (value i.unpair.2) w t

theorem value_nonstandard {w} (h : ¬ standard w) (t i l) :
    value (node t i l) w = run t i w := by
  unfold node
  rw [value]
  simp [h,args,run]

#print axioms insert_env
#print axioms value_env
#print axioms value_nonstandard
end CubicMin.Machine.QE
