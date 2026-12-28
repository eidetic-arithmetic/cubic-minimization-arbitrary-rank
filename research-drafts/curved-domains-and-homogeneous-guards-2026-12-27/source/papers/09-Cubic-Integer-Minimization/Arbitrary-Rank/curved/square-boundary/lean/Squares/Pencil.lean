import Squares.Kernels

/-!
The height and abscissa are separated. A is the whole height form, which
can be singular or zero. D is the varying part of the free constant block.
The raw objective allows a t² term with an arbitrary linear price d.
-/
noncomputable section
namespace Squares.One

structure Pencil (V : Type) [AddCommGroup V] [Module ℚ V] where
  a : ℚ
  b₀ : ℚ
  b₁ : ℚ
  q : ℤ → ℚ
  c : ℤ → ℚ
  q_deg : PolySeq 2 q
  c_deg : PolySeq 3 c
  A : Form V
  B : Form V
  D : Form V
  sa : Form.Sym A
  sb : Form.Sym B
  sd : Form.Sym D
  l₀ : Price V
  l₁ : Price V
  r₀ : Price V
  r₁ : Price V
  r₂ : Price V

namespace Pencil
variable {V : Type} [AddCommGroup V] [Module ℚ V] (P : Pencil V)

def b (x : ℤ) := P.b₀ + (x : ℚ)*P.b₁
def l (x : ℤ) := P.l₀ + (x : ℚ) • P.l₁
def r (x : ℤ) := P.r₀ + (x : ℚ) • (P.r₁ + (x : ℚ) • P.r₂)
def base (x : ℤ) := P.B + (x : ℚ) • P.D
def H (x : ℤ) (t : ℚ) := t • P.A + P.base x

theorem sym (x : ℤ) (t : ℚ) : Form.Sym (P.H x t) :=
  (P.sa.scale t).add (P.sb.add (P.sd.scale _))

theorem base_sym (x : ℤ) : Form.Sym (P.base x) := P.sb.add (P.sd.scale _)

def scalar (x : ℤ) (t : ℚ) := P.a*t^3 + P.b x*t^2 + P.q x*t + P.c x
def price (d : Price V) (x : ℤ) (t : ℚ) := t^2 • d + t • P.l x + P.r x

def raw (d : Price V) (x : ℤ) (t : ℚ) (v : V) :=
  P.H x t v v + 2*P.price d x t v + P.scalar x t

def val (x : ℤ) (t : ℚ) := P.raw 0 x t

theorem raw_eq (d : Price V) (x : ℤ) (t : ℚ) (v : V) :
    P.raw d x t v =
    P.a*t^3 + P.b x*t^2 + P.q x*t + P.c x +
      2*(t^2*d v + t*P.l x v + P.r x v) + t*P.A v v + P.base x v v := by
  simp only [raw,H,price,scalar,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem val_eq (x : ℤ) (t : ℚ) (v : V) :
    P.val x t v =
    P.a*t^3 + P.b x*t^2 + P.q x*t + P.c x +
      2*(t*P.l x v + P.r x v) + t*P.A v v + P.base x v v := by
  simp only [val,raw_eq,LinearMap.zero_apply,mul_zero,zero_add]

theorem eval_degree (v : V) : PolySeq 2 (fun x => P.r x v) := by
  exact (PolySeq.quadratic P.r₀ P.r₁ P.r₂).linear (LinearMap.applyₗ v)

/-- Subtract t·p from the old free vector. The top scalar changes. -/
def shear (p : V) : Pencil V :=
  { P with
    a := P.a - P.A p p
    b₀ := P.b₀ + P.B p p - 2*P.l₀ p
    b₁ := P.b₁ + P.D p p - 2*P.l₁ p
    q := fun x => P.q x - 2*P.r x p
    q_deg := P.q_deg.sub ((P.eval_degree p).scale 2)
    l₀ := P.l₀ - P.B p
    l₁ := P.l₁ - P.D p }

theorem shear_eq {p : V} {d : Price V} (h : P.A p = d) (x : ℤ) (t : ℚ) (v : V) :
    P.raw d x t (v - t • p) = (P.shear p).val x t v := by
  subst d
  rw [raw_eq,val_eq]
  simp only [shear,b,l,base,r,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,P.sa v p,P.sb v p,P.sd v p]
  ring

end Pencil
end Squares.One
