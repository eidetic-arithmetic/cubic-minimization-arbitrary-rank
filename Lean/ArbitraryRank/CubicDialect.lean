import CubicLoops
import CubicAlgebraic

/-!
A real-closed-field interface on natural number codes. Only the
operations for building individual sentences and evaluating them at
zero are required. Variable blocks contain a variable number of real
coordinates. No integer quantifier or exponential function occurs here.
-/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical

abbrev Env := ℕ → ℕ → ℝ*

def push {n : ℕ} (y : Space (Fin n)) (v : Env) : Env
  | 0 => fun i => if h : i < n then y ⟨i,h⟩ else 0
  | k+1 => v k

def bit (P : Prop) : ℝ* := if P then 1 else 0

theorem bit_on {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
theorem bit_off {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]

theorem bit_iff {P : Prop} : bit P = 1 ↔ P := by
  by_cases h : P <;> simp [bit,h]

theorem bit_and (P Q : Prop) : bit P * bit Q = bit (P ∧ Q) := by
  by_cases h : P <;> simp [bit,h]

theorem bit_not (P : Prop) : 1 - bit P = bit (¬P) := by
  by_cases h : P <;> simp [bit,h]

structure Dialect where
  coeff : ℕ → ℝ*
  alg : ∀ i, Alg (coeff i)
  all : ∀ x, Alg x → ∃ i, coeff i = x
  val : ℕ → Env → ℝ*
  lit : ℕ → ℕ
  nat : ℕ → ℕ
  var : ℕ → ℕ
  up : ℕ → ℕ
  add : ℕ → ℕ → ℕ
  sub : ℕ → ℕ → ℕ
  mul : ℕ → ℕ → ℕ
  inv : ℕ → ℕ
  pos : ℕ → ℕ
  bind : ℕ → ℕ → ℕ
  close : ℕ → Bool
  clit : Computable lit
  cnat : Computable nat
  cvar : Computable var
  cup : Computable up
  cadd : Computable₂ add
  csub : Computable₂ sub
  cmul : Computable₂ mul
  cinv : Computable inv
  cpos : Computable pos
  cbind : Computable₂ bind
  cclose : Computable close
  slit : ∀ i v, val (lit i) v = coeff i
  snat : ∀ n v, val (nat n) v = (n : ℝ*)
  svar : ∀ i v, val (var i) v = v 0 i
  sup : ∀ i n (y : Space (Fin n)) v, val (up i) (push y v) = val i v
  sadd : ∀ i j v, val (add i j) v = val i v + val j v
  ssub : ∀ i j v, val (sub i j) v = val i v - val j v
  smul : ∀ i j v, val (mul i j) v = val i v * val j v
  sinv : ∀ i v, val (inv i) v = (val i v)⁻¹
  spos : ∀ i v, val (pos i) v = bit (0 < val i v)
  sbind : ∀ n i v, val (bind n i) v =
    bit (∀ y : Space (Fin n), StdV y → val i (push y v) = 1)
  sclose : ∀ i, close i = true ↔ val i 0 = 1

structure Context where
  α : Type
  data : α → ℕ
  env : α → Env

instance : CoeSort Context Type := ⟨Context.α⟩

variable {D : Dialect} {A B C : Context}

abbrev Knows (A : Context) {β : Type} [Primcodable β] (f : A → β) := Reads A.data f

def Expr (D : Dialect) (A : Context) (f : A → ℝ*) : Prop :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ p : A, D.val (g (A.data p)) (A.env p) = f p

abbrev Says (D : Dialect) (A : Context) (P : A → Prop) :=
  Expr D A (fun p => bit (P p))

structure Pull (D : Dialect) (B A : Context) where
  f : B → A
  data : Knows B (fun p => A.data (f p))
  up : ℕ → ℕ
  comp : Computable up
  spec : ∀ p i, D.val (up i) (B.env p) = D.val i (A.env (f p))

instance : CoeFun (Pull D B A) (fun _ => B → A) := ⟨Pull.f⟩

def Pull.id (D : Dialect) (A : Context) : Pull D A A :=
  ⟨_root_.id,Reads.input _,_root_.id,Computable.id,fun _ _ => rfl⟩

def Pull.thenDo (j : Pull D B A) (k : Pull D C B) : Pull D C A where
  f p := j (k p)
  data := j.data.pull (a := k.f) k.data
  up := k.up ∘ j.up
  comp := k.comp.comp j.comp
  spec p i := (k.spec p _).trans (j.spec _ i)

theorem Pull.known {β : Type} [Primcodable β] (j : Pull D B A) {g : A → β}
    (h : Knows A g) : Knows B (fun p => g (j p)) := h.pull (a := j.f) j.data

theorem Expr.pull {g : A → ℝ*} (h : Expr D A g) (j : Pull D B A) :
    Expr D B (fun p => g (j p)) := by
  obtain ⟨F,hF,eF⟩ := h
  obtain ⟨G,hG,eG⟩ := j.data
  refine ⟨_,j.comp.comp (hF.comp hG),fun p => ?_⟩
  rw [eG,j.spec,eF]

theorem Says.pull {P : A → Prop} (h : Says D A P) (j : Pull D B A) :
    Says D B (fun p => P (j p)) := Expr.pull h j

def Context.closed : Context := ⟨ℕ,id,fun _ => 0⟩

theorem Says.closed {P : ℕ → Prop} (h : Says D Context.closed P) :
    ComputablePred P := by
  obtain ⟨g,hg,he⟩ := h
  refine ComputablePred.computable_iff.mpr ⟨_,D.cclose.comp hg,funext fun p => propext ?_⟩
  have ee : D.val (g p) 0 = bit (P p) := he p
  rw [D.sclose,ee,bit_iff]

#print axioms Expr.pull
#print axioms Says.closed
end CubicMin.Machine
