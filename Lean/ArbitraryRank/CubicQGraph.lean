import CubicQLiteral
import CubicQClose

/-! Uniform graph compilation on standard assignments. Malformed graph codes are interpreted by the same total unique-value rule as all other codes. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

open Encodable

def node (tag args : ℕ) (l : Code) := Nat.pair (encode l) (Nat.pair tag args) + 1
def payload (z : ℕ) := (decode (α := Code) (z-1).unpair.1).getD []
def realVal (z : ℕ) (v : Input) := eval (payload z) v
@[simp] theorem real_node (t i l v) : realVal (node t i l) v = eval l v := by
  simp [realVal,payload,node]

theorem c_payload {i : A → ℕ} (h : Seen A i) : Seen A (fun p => payload (i p)) :=
  ((h.sub (Reads.const 1)).first).map (Computable.decode.option_getD (Computable.const []))

theorem Coords.value {i : A → ℕ} {v : A → Input} {x : A → ℝ} (h : Coords A v)
    (hi : Seen A i) (hx : Expr A x) : Says A (fun p => realVal (i p) (v p) = x p) :=
  h.eval (c_payload hi) hx

theorem Coords.use {i : A → ℕ} {v : A → Input} {P : A → ℝ → Prop} (h : Coords A v)
    (hi : Seen A i) (hp : Says (above A) (fun p => P p.1 p.2)) :
    Says A (fun p => P p (realVal (i p) (v p))) := by
  refine (Says.ex (A := A) (P := fun p x => realVal (i p) (v p) = x ∧ P p x)
    ((h.lift.value (previous hi) Expr.top).and hp)).congr fun p => ?_
  simp

def Gives (f : ℕ → Input → ℝ) :=
  ∃ g : ℕ → Code, Computable g ∧ ∀ i v, eval (g i) v = f i v

def raw : Zone := ⟨ℕ × Input,Prod.fst,Prod.snd⟩

theorem gives {f : ℕ → Input → ℝ}
    (h : Says (above raw) (fun p => f p.1.1 p.1.2 = p.2)) : Gives f := by
  obtain ⟨g,hg,he⟩ := program_eval (A := raw) (f := fun p => f p.1 p.2)
    (P := fun p y => f p.1 p.2 = y) h (fun _ _ => Iff.rfl)
  exact ⟨g,hg,fun i v => he (i,v)⟩

theorem givenData : Seen raw (fun p => p.1) := Reads.input _

theorem Gives.literal : Gives (fun i _ => number i) :=
  gives (Says.number (previous givenData) Expr.top)

theorem Gives.nat : Gives (fun i _ => (i:ℝ)) :=
  gives ((Expr.nat (previous givenData)).eq Expr.top)

theorem Gives.variable : Gives (fun i v => v (Nat.pair 0 i)) :=
  gives ((Expr.input ((Reads.const 0).codePair givenData)).lift.eq Expr.top)

theorem Gives.unary (op : ℝ → ℝ)
    (h : ∀ {B : Zone} {x : B → ℝ}, Expr B x → Expr B (fun p => op (x p))) :
    Gives (fun i v => op (realVal i v)) := by
  apply gives
  exact (Coords.current (A := raw)).lift.use (P := fun (p : above raw) x => op x = p.2)
    (previous givenData) ((h Expr.top).eq Expr.top.lift)

theorem Gives.binary (op : ℝ → ℝ → ℝ)
    (h : ∀ {B : Zone} {x y : B → ℝ}, Expr B x → Expr B y → Expr B (fun p => op (x p) (y p))) :
    Gives (fun i v => op (realVal i.unpair.1 v) (realVal i.unpair.2 v)) := by
  apply gives
  refine (Coords.current (A := raw)).lift.use
    (P := fun (p : above raw) x => op x (realVal p.1.1.unpair.2 p.1.2) = p.2)
    (previous givenData.first) ?_
  exact (Coords.current (A := raw)).lift.lift.use
    (P := fun (p : above (above raw)) y => op p.2 y = p.1.2) (previous (previous givenData.second))
    ((h Expr.top.lift Expr.top).eq Expr.top.lift.lift)

theorem testZero :
    ∃ g : ℕ → Bool, Computable g ∧ ∀ i, g i = true ↔ realVal i 0 = 1 := by
  let D : Zone := ⟨ℕ,id,fun _ => 0⟩
  have he : Says D (fun p => realVal p 0 = 1) :=
    (Coords.current (A := D)).value (Reads.input _) Expr.one
  obtain ⟨f,hf,ef⟩ := he.program
  obtain ⟨g,hg,eg⟩ := c_close ((Reads.input (id : ℕ → ℕ)).map hf)
  simp only [id_eq] at eg
  exact ⟨g,hg,fun i => by rw [eg,close_spec];exact ef i⟩

#print axioms Gives.literal
#print axioms Gives.unary
#print axioms Gives.binary
#print axioms testZero
end CubicMin.Machine.QE
