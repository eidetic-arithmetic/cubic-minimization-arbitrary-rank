import CubicRealCircuit

/-! Evaluation reads only variables, algebraic constants, field
operations and signs. Finite conjunctions and sums are expanded. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
variable {Γ ι : Type} {f g : Env Γ → ℝ}

namespace Code

def eval (y : Env Γ) : {f : Env Γ → ℝ} → Code f → ℝ
  | _, .var i => y i
  | _, .lit x _ => x
  | _, .add a b => a.eval y + b.eval y
  | _, .sub a b => a.eval y - b.eval y
  | _, .mul a b => a.eval y * b.eval y
  | _, .inv a => (a.eval y)⁻¹
  | _, .sign a => sg (a.eval y)

theorem eval_eq (a : Code f) (y) : a.eval y = f y := by
  induction a <;> simp_all [eval]

theorem on_base (a : Code f) {y} (hy : ∀ i, y i ∈ base) : a.eval y ∈ base := by
  induction a with
  | var i => exact hy i
  | lit _ h => exact h
  | add _ _ h k => exact base.add_mem h k
  | sub _ _ h k => exact base.sub_mem h k
  | mul _ _ h k => exact base.mul_mem h k
  | inv _ h => exact base.inv_mem h
  | sign a _ =>
    rw [eval]
    rcases lt_trichotomy (a.eval y) 0 with h|h|h
    · rw [sg_neg h];exact base.neg_mem base.one_mem
    · rw [h,sg_zero];exact base.zero_mem
    · rw [sg_pos h];exact base.one_mem

def listSum {f : ι → Env Γ → ℝ} (a : ∀ i, Code (f i)) (s : List ι) :
    Code fun y => (s.map fun i => f i y).sum :=
  match s with
  | [] => zero
  | i :: t => (a i).add (listSum a t)

def sum {f : ι → Env Γ → ℝ} (s : Finset ι) (a : ∀ i, Code (f i)) :
    Code fun y => ∑ i ∈ s, f i y :=
  (listSum a s.toList).congr fun _ => by rw [Finset.sum_map_toList]

def eq (a : Code f) (b : Code g) : Test fun y => f y = g y :=
  Test.congr (a.sub b).vanishes fun _ => sub_eq_zero

def lt (a : Code f) (b : Code g) : Test fun y => f y < g y :=
  Test.congr (b.sub a).pos fun _ => sub_pos

def le (a : Code f) (b : Code g) : Test fun y => f y ≤ g y :=
  Test.congr (Test.neg (b.lt a)) fun _ => not_lt

end Code

namespace Test
variable {p : ι → Env Γ → Prop}

def allList (a : ∀ i, Test (p i)) : ∀ l : List ι, Test (fun y => ∀ i ∈ l, p i y)
  | [] => Test.congr yes fun _ => by simp
  | i::l => Test.congr (both (a i) (allList a l)) fun _ => by simp

def anyList (a : ∀ i, Test (p i)) : ∀ l : List ι, Test (fun y => ∃ i ∈ l, p i y)
  | [] => Test.congr no fun _ => by simp
  | i::l => Test.congr (either (a i) (anyList a l)) fun _ => by simp

def each [Fintype ι] (a : ∀ i, Test (p i)) : Test fun y => ∀ i, p i y :=
  Test.congr (allList a Finset.univ.toList) fun _ => by simp

def answer {r : Env Empty → Prop} (a : Test r) : Bool := decide (0 < a.eval 0)
theorem correct {r : Env Empty → Prop} (a : Test r) : answer a = true ↔ r 0 := by
  rw [answer,decide_eq_true_iff,Code.eval_eq]
  exact flag_pos

end Test
#print axioms Code.on_base
#print axioms Test.correct
end CubicMin.RealQE
