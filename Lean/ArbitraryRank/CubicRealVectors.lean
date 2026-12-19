import CubicRealLogic
import CubicHomogeneous
import CubicMatrix

/-! Compile vector and matrix operations by their entries, with
algebraic constant linear forms and tensors. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RCF
variable {Γ ι κ : Type}

structure Tuple (v : Space Γ → Space ι) where
  get : ∀ i, Expr fun x => v x i

namespace Tuple
variable {v w : Space Γ → Space ι}

def vars : Tuple (id : Space Γ → Space Γ) := ⟨Expr.var⟩
def last : Tuple (fun x : Space (Γ ⊕ ι) => x ∘ Sum.inr) := ⟨fun i => Expr.var (Sum.inr i)⟩
def lift (κ : Type) (a : Tuple v) : Tuple (fun x : Space (Γ ⊕ κ) => v (x ∘ Sum.inl)) :=
  ⟨fun i => (a.get i).up κ⟩
def lit {x : Space ι} (hx : AlgV x) : Tuple fun _ : Space Γ => x :=
  ⟨fun i => Expr.lit (hx i)⟩
def zero : Tuple fun _ : Space Γ => (0 : Space ι) := lit AlgV.zero
def add (a : Tuple v) (b : Tuple w) : Tuple fun x => v x + w x :=
  ⟨fun i => (a.get i).add (b.get i)⟩
def sub (a : Tuple v) (b : Tuple w) : Tuple fun x => v x - w x :=
  ⟨fun i => (a.get i).sub (b.get i)⟩
def smul (a : Tuple v) {f : Space Γ → ℝ*} (b : Expr f) : Tuple fun x => f x • v x :=
  ⟨fun i => b.mul (a.get i)⟩
def affine (a : Tuple v) : Tuple fun x => aff (v x) :=
  ⟨fun i => match i with
    | none => Expr.one
    | some j => a.get j⟩

theorem std (a : Tuple v) {x : Space Γ} (hx : StdV x) : StdV (v x) :=
  fun i => (a.get i).std hx

variable [Fintype ι]

def eq (a : Tuple v) (b : Tuple w) : Check fun x => v x = w x :=
  (Check.each fun i => (a.get i).eq (b.get i)).congr fun _ _ => funext_iff.symm

def form (a : Tuple v) {l : Form ι} (h : AlgL l) : Expr fun x => l (v x) :=
  (Expr.sum fun i => (a.get i).mul (Expr.lit (h (unitV_alg i)))).congr fun _ =>
    (Form.expand _ _).symm

def map (a : Tuple v) {A : MapV ι κ} (h : AlgMap A) : Tuple fun x => A (v x) :=
  ⟨fun i => a.form (h.row i)⟩

def tri {u : Space Γ → Space ι} (a : Tuple v) (b : Tuple w) (d : Tuple u) {T : Trilin ι}
    (h : ∀ i j k, Alg (T (unitV i) (unitV j) (unitV k))) :
    Expr fun x => T (v x) (w x) (u x) :=
  (Expr.sum fun k => Expr.sum fun j => Expr.sum fun i =>
    (d.get k).mul ((b.get j).mul ((a.get i).mul (Expr.lit (h i j k))))).congr fun _ =>
    (Trilin.expand _ _ _ _).symm

def bil (a : Tuple v) (b : Tuple w) {B : Bilin ι}
    (h : ∀ i, AlgL (B (unitV i))) : Expr fun x => B (v x) (w x) :=
  (Expr.sum fun i => (a.get i).mul (b.form (h i))).congr fun x => by
    conv_rhs => rw [← unitV_sum (v x)]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

def asMap {T : Space Γ → Entries ι κ} (t : Tuple T) (a : Tuple v) :
    Tuple fun x => lin (T x) (v x) :=
  ⟨fun i => (Expr.sum fun j => (a.get j).mul (t.get (i,j))).congr fun _ =>
    (lin_apply _ _ _).symm⟩

end Tuple
#print axioms Tuple.tri
end CubicMin.RCF
