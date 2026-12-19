import CubicAlgebraic

/-! A typed syntax for finite real tests. Sum, conjunction and
quantification over a tuple are finite binders. The coefficient sort
is the field of real algebraic numbers. Division has value zero at
zero, as it does in the geometric proof. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RCF
variable {Γ Δ ι : Type}

inductive Term (Γ : Type) : Type 1 where
  | var (i : Γ)
  | lit (a : ℝ*) (alg : Alg a)
  | add (s t : Term Γ)
  | sub (s t : Term Γ)
  | mul (s t : Term Γ)
  | div (s t : Term Γ)
  | abs (s : Term Γ)
  | pow (s : Term Γ) (n : ℕ)
  | sum {ι : Type} [Fintype ι] (s : ι → Term Γ)

namespace Term

noncomputable def eval (x : Space Γ) : Term Γ → ℝ*
  | var i => x i
  | lit a _ => a
  | add s t => eval x s + eval x t
  | sub s t => eval x s - eval x t
  | mul s t => eval x s * eval x t
  | div s t => eval x s / eval x t
  | abs s => |eval x s|
  | pow s n => eval x s ^ n
  | sum s => ∑ i, eval x (s i)

noncomputable def rename (j : Γ → Δ) : Term Γ → Term Δ
  | var i => var (j i)
  | lit a h => lit a h
  | add s t => add (rename j s) (rename j t)
  | sub s t => sub (rename j s) (rename j t)
  | mul s t => mul (rename j s) (rename j t)
  | div s t => div (rename j s) (rename j t)
  | abs s => abs (rename j s)
  | pow s n => pow (rename j s) n
  | sum s => sum (fun i => rename j (s i))

theorem eval_rename (j : Γ → Δ) (x : Space Δ) (t : Term Γ) :
    (t.rename j).eval x = t.eval (x ∘ j) := by
  induction t <;> simp_all [rename,eval]

theorem std {x : Space Γ} (hx : StdV x) (t : Term Γ) : Std (t.eval x) := by
  induction t with
  | var i => exact hx _
  | lit _ h => exact h.std
  | add _ _ hs ht => exact hs.add ht
  | sub _ _ hs ht => exact hs.sub ht
  | mul _ _ hs ht => exact hs.mul ht
  | div _ _ hs ht => exact hs.div ht
  | abs _ hs => exact hs.abs
  | pow t n hs =>
    change Std (eval x t ^ n)
    exact stdField.pow_mem (show eval x t ∈ stdField from hs) n
  | sum _ h => exact Std.sum fun i _ => h i

end Term

inductive Formula : Type → Type 1 where
  | eq {Γ : Type} (s t : Term Γ) : Formula Γ
  | le {Γ : Type} (s t : Term Γ) : Formula Γ
  | lt {Γ : Type} (s t : Term Γ) : Formula Γ
  | neg {Γ : Type} (p : Formula Γ) : Formula Γ
  | both {Γ : Type} (p q : Formula Γ) : Formula Γ
  | each {Γ : Type} {ι : Type} [Fintype ι] (p : ι → Formula Γ) : Formula Γ
  | univ {Γ : Type} (ι : Type) [Fintype ι] (p : Formula (Γ ⊕ ι)) : Formula Γ

def Formula.holds : {Γ : Type} → Formula Γ → Space Γ → Prop
  | _, .eq s t, x => s.eval x = t.eval x
  | _, .le s t, x => s.eval x ≤ t.eval x
  | _, .lt s t, x => s.eval x < t.eval x
  | _, .neg p, x => ¬ p.holds x
  | _, .both p q, x => p.holds x ∧ q.holds x
  | _, @Formula.each _ _ _ p, x => ∀ i, (p i).holds x
  | _, @Formula.univ _ ι _ p, x => ∀ y : Space ι, StdV y → p.holds (Sum.elim x y)

/-- A decision for closed real sentences, independent of the
integer optimization problem. -/
structure Decision where
  run : Formula Empty → Bool
  spec : ∀ p, run p = true ↔ p.holds 0

/-- Expressions and predicates are compiled together with their
correctness proofs at the free variables. -/
structure Expr (f : Space Γ → ℝ*) where
  term : Term Γ
  spec : ∀ x, term.eval x = f x

structure Check (p : Space Γ → Prop) where
  code : Formula Γ
  spec : ∀ x, StdV x → (code.holds x ↔ p x)

namespace Expr
variable {f g : Space Γ → ℝ*}

def var (i : Γ) : Expr fun x => x i := ⟨.var i,fun _ => rfl⟩
def lit {a : ℝ*} (ha : Alg a) : Expr fun _ : Space Γ => a := ⟨.lit a ha,fun _ => rfl⟩
noncomputable def zero : Expr fun _ : Space Γ => 0 := lit Alg.zero
noncomputable def one : Expr fun _ : Space Γ => 1 := lit Alg.one
noncomputable def int (i : ℤ) : Expr fun _ : Space Γ => (i : ℝ*) := lit (RatVal.alg ⟨i,by simp⟩)
noncomputable def nat (i : ℕ) : Expr fun _ : Space Γ => (i : ℝ*) := lit (RatVal.alg ⟨i,by simp⟩)

def congr (a : Expr f) (h : ∀ x, f x = g x) : Expr g :=
  ⟨a.term,fun x => (a.spec x).trans (h x)⟩

def rename (a : Expr f) (j : Γ → Δ) : Expr fun x => f (x ∘ j) :=
  ⟨a.term.rename j,fun x => (a.term.eval_rename j x).trans (a.spec _)⟩
def up (ι : Type) (a : Expr f) : Expr fun x : Space (Γ ⊕ ι) => f (x ∘ Sum.inl) :=
  a.rename Sum.inl

def add (a : Expr f) (b : Expr g) : Expr fun x => f x + g x :=
  ⟨.add a.term b.term,fun x => congrArg₂ (· + ·) (a.spec x) (b.spec x)⟩
def sub (a : Expr f) (b : Expr g) : Expr fun x => f x - g x :=
  ⟨.sub a.term b.term,fun x => congrArg₂ (· - ·) (a.spec x) (b.spec x)⟩
def mul (a : Expr f) (b : Expr g) : Expr fun x => f x * g x :=
  ⟨.mul a.term b.term,fun x => congrArg₂ (· * ·) (a.spec x) (b.spec x)⟩
def div (a : Expr f) (b : Expr g) : Expr fun x => f x / g x :=
  ⟨.div a.term b.term,fun x => congrArg₂ (· / ·) (a.spec x) (b.spec x)⟩
noncomputable def abs (a : Expr f) : Expr fun x => |f x| :=
  ⟨.abs a.term,fun x => congrArg (|·|) (a.spec x)⟩
noncomputable def pow (a : Expr f) (n : ℕ) : Expr fun x => f x ^ n :=
  ⟨.pow a.term n,fun x => congrArg (· ^ n) (a.spec x)⟩
def sum [Fintype ι] {s : ι → Space Γ → ℝ*} (a : ∀ i, Expr (s i)) :
    Expr fun x => ∑ i, s i x :=
  ⟨.sum fun i => (a i).term,fun x => Finset.sum_congr rfl fun i _ => (a i).spec x⟩

def eq (a : Expr f) (b : Expr g) : Check fun x => f x = g x :=
  ⟨.eq a.term b.term,fun x _ => by rw [Formula.holds,a.spec,b.spec]⟩
def le (a : Expr f) (b : Expr g) : Check fun x => f x ≤ g x :=
  ⟨.le a.term b.term,fun x _ => by rw [Formula.holds,a.spec,b.spec]⟩
def lt (a : Expr f) (b : Expr g) : Check fun x => f x < g x :=
  ⟨.lt a.term b.term,fun x _ => by rw [Formula.holds,a.spec,b.spec]⟩

theorem std (a : Expr f) {x : Space Γ} (hx : StdV x) : Std (f x) :=
  (a.spec x) ▸ a.term.std hx

end Expr

#print axioms Term.eval_rename
end CubicMin.RCF
