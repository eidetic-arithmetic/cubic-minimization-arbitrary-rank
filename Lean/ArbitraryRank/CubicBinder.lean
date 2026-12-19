import CubicShape

/-! Compilation under a guard and quantification over vectors indexed by a variable finite type. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {ι : A → Type} {s : Shape A ι} {x : (p : A) → Space (ι p)}

def Context.restrict (P : A → Prop) : Context :=
  ⟨Subtype P,fun p => A.data p.val, fun p => A.env p.val⟩

def inclusion (D : Dialect) (P : A → Prop) : Pull D (Context.restrict P) A :=
  ⟨Subtype.val,Reads.input _,id,Computable.id,fun _ _ => rfl⟩

theorem Expr.cases {P : A → Prop} {f : A → ℝ*} (h : Says D A P)
    (yes : ∀ {B : Context} (j : Pull D B A), (∀ p, P (j p)) → Expr D B (fun p => f (j p)))
    (no : ∀ {B : Context} (j : Pull D B A), (∀ p, ¬P (j p)) → Expr D B (fun p => f (j p))) :
    Expr D A f := by
  obtain ⟨F,hF,eF⟩ := yes (inclusion D P) (fun p => p.2)
  obtain ⟨G,hG,eG⟩ := no (inclusion D (fun p => ¬ P p)) (fun p => p.2)
  let u (r : ℕ → ℕ) (p : A) := D.val (r (A.data p)) (A.env p)
  have hf : Expr D A (u F) := ⟨F,hF,fun _ => rfl⟩
  have hg : Expr D A (u G) := ⟨G,hG,fun _ => rfl⟩
  refine (h.ite hf hg).congr fun p => ?_
  split
  · exact eF ⟨p,‹_›⟩
  · exact eG ⟨p,‹_›⟩

theorem Says.guard {P : A → Prop} {Q : (p : A) → P p → Prop} (h : Says D A P)
    (body : ∀ {B : Context} (j : Pull D B A) (hp : ∀ p, P (j p)),
      Says D B (fun p => Q (j p) (hp p))) :
    Says D A (fun p => ∀ hp : P p, Q p hp) := by
  refine Expr.cases h ?_ ?_
  · intro B j hp
    exact Says.congr (body j hp) fun p => ⟨fun hh _ => hh,fun hh => hh (hp p)⟩
  intro B j hp
  exact Says.yes.congr fun p => ⟨fun _ h' => (hp p h').elim,fun _ => trivial⟩

theorem Says.guarded {P Q : A → Prop} (h : Says D A P)
    (body : ∀ {B : Context} (j : Pull D B A), (∀ p, P (j p)) →
      Says D B (fun p => Q (j p))) :
    Says D A (fun p => P p → Q p) :=
  h.guard (Q := fun p _ => Q p) body

def Vector (D : Dialect) (s : Shape A ι) (x : (p : A) → Space (ι p)) : Prop :=
  ∀ ⦃B : Context⦄ (j : Pull D B A) (i : (p : B) → ι (j p)), (s.atP j).Slot i →
    Expr D B (fun p => x (j p) (i p))

theorem Vector.pull (h : Vector D s x) (j : Pull D B A) :
    Vector D (s.atP j) (fun p => x (j p)) :=
  fun ⦃_⦄ k i hi => h (j.thenDo k) i hi

theorem Vector.get (h : Vector D s x) {i : ∀ p, ι p} (hi : s.Slot i) :
    Expr D A (fun p => x p (i p)) := h (Pull.id D A) i hi

def Context.block (s : Shape A ι) : Context where
  α := Σ p : A, {y : Space (Fin (s.size p)) // StdV y}
  data p := A.data p.1
  env p := push p.2.val (A.env p.1)

def outside (D : Dialect) (s : Shape A ι) : Pull D (Context.block s) A :=
  ⟨Sigma.fst,Reads.input _,D.up,D.cup,fun p i => D.sup i _ p.2.val _⟩

def vars (s : Shape A ι) (p : (Context.block s).α) : Space (ι p.1) :=
  p.2.val ∘ s.key p.1

theorem inputVars (D : Dialect) (s : Shape A ι) :
    Vector D (s.atP (outside D s)) (vars s) := by
  intro B j i hi
  obtain ⟨F,hF,eF⟩ := hi
  refine ⟨_,j.comp.comp (D.cvar.comp hF),fun p => ?_⟩
  rw [j.spec,D.svar,eF]
  let q : Σ p : A, {y : Space (Fin (s.size p)) // StdV y} := j p
  change push q.2.val (A.env q.1) 0 (s.key q.1 (i p)).val = q.2.val (s.key q.1 (i p))
  simp [push]

theorem Says.allV {P : (p : A) → Space (ι p) → Prop} (s : Shape A ι)
    (h : ∀ {B : Context} (j : Pull D B A) (y : (p : B) → Space (ι (j p))),
      Vector D (s.atP j) y → (∀ p, StdV (y p)) → Says D B (fun p => P (j p) (y p))) :
    Says D A (fun p => ∀ y, StdV y → P p y) := by
  obtain ⟨N,hN,eN⟩ := s.known
  obtain ⟨F,hF,eF⟩ := h (outside D s) _ (inputVars D s) (fun p i => p.2.property _)
  refine ⟨_,D.cbind.comp hN hF,fun p => ?_⟩
  rw [eN,D.sbind]
  apply congrArg bit
  apply propext
  have eh (y : Space (Fin (s.size p))) (hy : StdV y) :
      D.val (F (A.data p)) (push y (A.env p)) = bit (P p (y ∘ s.key p)) :=
    eF ⟨p,y,hy⟩
  constructor
  · intro he y hy
    have hu := eh (y ∘ (s.key p).symm) (fun _ => hy _)
    rw [he (y ∘ (s.key p).symm) (fun _ => hy _),Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at hu
    exact bit_iff.mp hu.symm
  intro he y hy
  rw [eh y hy,bit_iff]
  exact he _ (fun _ => hy _)

theorem Says.exV {P : (p : A) → Space (ι p) → Prop} (s : Shape A ι)
    (h : ∀ {B : Context} (j : Pull D B A) (y : (p : B) → Space (ι (j p))),
      Vector D (s.atP j) y → (∀ p, StdV (y p)) → Says D B (fun p => P (j p) (y p))) :
    Says D A (fun p => ∃ y, StdV y ∧ P p y) :=
  (Says.allV (P := fun p y => ¬P p y) s
    (fun j y h' h'' => (h j y h' h'').no)).no.congr fun _ => by simp

#print axioms Says.guard
#print axioms Says.allV
end CubicMin.Machine
