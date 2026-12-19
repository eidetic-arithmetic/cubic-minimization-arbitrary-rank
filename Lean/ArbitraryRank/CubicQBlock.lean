import CubicQTuple
import CubicQGraph

/-! The environment is indexed by a pair consisting of a block depth and a coordinate. Compile shifts and quantification over an entire new block. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

def tail (v : Input) (i : ℕ) := v (Nat.pair (i.unpair.1+1) i.unpair.2)
def insert (n : ℕ) (x v : Input) (i : ℕ) :=
  if i.unpair.1 = 0 then if i.unpair.2 < n then x i.unpair.2 else 0
  else v (Nat.pair (i.unpair.1-1) i.unpair.2)

theorem Coords.tail : Coords A (fun p => QE.tail (A.env p)) := by
  intro B j i hi
  exact (Expr.input (hi.first.succ.codePair hi.second)).congr fun _ => by simp only [QE.tail,j.env]

theorem Gives.up : Gives (fun i v => realVal i (tail v)) :=
  gives ((Coords.tail (A := raw)).lift.value (previous givenData) Expr.top)

theorem manySeen {β : Type} [Primcodable β] {f : A → β} {n : A → ℕ} (h : Seen A f) :
    Seen (many n) (fun p => f p.1) :=
  h.pull (a := fun p : many n => p.1) (Reads.input _)

theorem Coords.insert {n : A → ℕ} (hn : Seen A n) :
    Coords (many n) (fun p => QE.insert (n p.1) p.2 (A.env p.1)) := by
  intro B j i hi
  have hk := j.see (manySeen (n := n) hn)
  have low := Says.natLe hi.second.succ hk
  have atZero := Says.natEq hi.first (Reads.const 0)
  have a := Expr.input hi.second
  have b := Expr.input (((hi.first.sub (Reads.const 1)).codePair hi.second).add hk)
  refine (atZero.branch (low.branch a Expr.zero) b).congr fun p => ?_
  rw [← j.env]
  change (if (i p).unpair.1 = 0 then
    (if (i p).unpair.2+1 ≤ n (j p).1 then
      stack (n (j p).1) (j p).2 (A.env (j p).1) (i p).unpair.2 else 0)
    else stack (n (j p).1) (j p).2 (A.env (j p).1)
      (Nat.pair ((i p).unpair.1-1) (i p).unpair.2 + n (j p).1)) = _
  simp only [stack_high,QE.insert,Nat.succ_le_iff]
  split
  · split
    · rename_i h
      exact stack_low h _ _
    · rfl
  rfl

def universal (n z : ℕ) (v : Input) := ∀ x, realVal z (insert n x v) = 1

theorem Gives.bind : Gives (fun i v => RealQE.flag (universal i.unpair.1 i.unpair.2 v)) := by
  have hv : Says raw (fun p => universal p.1.unpair.1 p.1.unpair.2 p.2) := by
    refine Says.allTuple (A := raw)
      (P := fun p x => realVal p.1.unpair.2 (insert p.1.unpair.1 x p.2) = 1)
      givenData.first ?_
    exact (Coords.insert givenData.first).value (manySeen givenData.second) Expr.one
  exact gives (Expr.eq hv.lift Expr.top)

#print axioms Coords.insert
#print axioms Gives.bind
end CubicMin.Machine.QE
