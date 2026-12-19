import CubicProofRecord
import CubicProofGrid

/-! Extensional checks for recursive calls. All universal tests on y use the positive real torus of the proposed child subspace. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {D : Dialect} {P Q : Book} {m v w u c b : ℕ} {M : Op (Fin m)}
  {s : PowerSystem (Fin m)} {l : Form (Fin m)} {a : ℝ*}

def Routes (D : Dialect) (P : Book) (w : ℕ) (F : Space (Fin m) → Prop) :=
  ∀ y, StdV y → PositivePart (plane m w) y → F y → Cites D P w y

theorem Routes.mono {F : Space (Fin m) → Prop}
    (h : Routes D P w F) (hp : P ⊆ Q) : Routes D Q w F :=
  fun _ hs ht hf => (h _ hs ht hf).mono hp

def Send (D : Dialect) (M : Op (Fin m)) (P : Book) (v w c : ℕ)
    (s : PowerSystem (Fin m)) (l : Form (Fin m)) (a : ℝ*) :=
  (∀ x, ZedV x → Box c x → x ∈ plane m v → l (M x) = 0 →
    x ∈ plane m w ∧ M x ∈ plane m w) ∧
  ∀ r, ZedV r → Box c r → r ∈ plane m v → exponential (l (M r)) = a →
    Routes D P w (fun y => s.polynomial (exponentiate (M r) * y))

def Drop (D : Dialect) (M : Op (Fin m)) (P : Book) (v c : ℕ)
    (s : PowerSystem (Fin m)) (l : Form (Fin m)) (a : ℝ*) :=
  Cert v (weights M l) a c ∧ ∃ w ≤ c, Send D M P v w c s l a

theorem Drop.mono (h : Drop D M P v c s l a) (hp : P ⊆ Q) : Drop D M Q v c s l a := by
  obtain ⟨hc,w,hw,hh,ht⟩ := h
  exact ⟨hc,w,hw,hh,fun r hz hb hv he => (ht r hz hb hv he).mono hp⟩

def Tops (D : Dialect) (P : Book) (v u b : ℕ) (s : PowerSystem (Fin m)) :=
  s.Strict → ∀ z, ZedV z → Box b z → z ∈ plane m v → z ∉ plane m u →
    Routes D P v (s.leading z).polynomial

theorem Tops.mono (h : Tops D P v u b s) (hp : P ⊆ Q) : Tops D Q v u b s :=
  fun hs z hz hb hv hu => (h hs z hz hb hv hu).mono hp

theorem exp_mul {ι : Type} (x y : Space ι) :
    exponentiate (x+y) = exponentiate x * exponentiate y :=
  funext fun _ => exponential_add _ _

#print axioms Drop.mono
#print axioms Tops.mono
#print axioms exp_mul
end CubicMin.Machine.Powers
