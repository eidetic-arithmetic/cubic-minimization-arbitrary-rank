import CubicCertificateLattice

/-! Fixed-width input for the certificate verifier and a norm built directly
from the monic relation for the generator of a cubic order. -/
namespace CubicDenseCertificates
open CubicNormCertificates CubicCertificateLattice

private def power (p : Expr) : ℕ → Expr
  | 0 => .c 1
  | n+1 => .mul p (power p n)

private def term (k : Key) (a : ℤ) : Expr :=
  .mul (.c a) (.mul (power (.var 0) k.1) (.mul (power (.var 1) k.2.1) (power (.var 2) k.2.2)))

def form {n : ℕ} (keys : Fin n → Key) (a : Fin n → ℤ) : Expr :=
  (List.ofFn fun k => term (keys k) (a k)).foldr .add (.c 0)

def cubics : Fin 10 → Key :=
  ![(3,0,0),(2,1,0),(2,0,1),(1,2,0),(1,1,1),(1,0,2),(0,3,0),(0,2,1),(0,1,2),(0,0,3)]
def quadratics : Fin 6 → Key := ![(2,0,0),(1,1,0),(1,0,1),(0,2,0),(0,1,1),(0,0,2)]
def linears : Fin 3 → Key := ![(1,0,0),(0,1,0),(0,0,1)]

structure DenseStep where
  cubic : Fin 10 → ℤ
  quadratic : Fin 3 → Fin 6 → ℤ

structure Dense where
  steps : List DenseStep
  output : Mat
  value : ℤ
  residueLift : Vec

def Dense.certificate (d : Dense) : Certificate :=
  ⟨d.steps.map (fun s => ⟨form cubics s.cubic, fun i => form quadratics (s.quadratic i)⟩),
   fun i => form linears (d.output i), d.value, d.residueLift⟩

private def detExpr (M : Fin 3 → Fin 3 → Expr) : Expr :=
  let t (i j k : Fin 3) := Expr.mul (M 0 i) (.mul (M 1 j) (M 2 k))
  .add (.add (t 0 1 2) (.add (t 1 2 0) (t 2 0 1)))
    (.mul (.c (-1)) (.add (t 2 1 0) (.add (t 1 0 2) (t 0 2 1))))

/-- θ³ = a+bθ+cθ² in the power basis (1,θ,θ²). -/
def columns {T : Type} (add mul : T → T → T) (a b c : T) (x : Fin 3 → T) :
    Fin 3 → Fin 3 → T :=
  let shift (v : Fin 3 → T) : Fin 3 → T :=
    ![mul a (v 2),add (v 0) (mul b (v 2)),add (v 1) (mul c (v 2))]
  fun i j => ![x,shift x,shift (shift x)] j i

def orderNorm (a b c : ℤ) : Expr := detExpr (columns .add .mul (.c a) (.c b) (.c c) .var)

theorem orderNorm_val (a b c : ℤ) (x : Vec) :
    (orderNorm a b c).val x = Matrix.det (columns (·+·) (·*·) a b c x) := by
  rw [Matrix.det_fin_three]
  simp [orderNorm,detExpr,columns,Expr.val]
  ring

def test (a b c : ℤ) (A : Mat) (offset : Vec) (T : ℤ) (d : Dense) : Bool :=
  verify (orderNorm a b c) A offset T d.certificate

theorem test_sound {a b c T : ℤ} {A : Mat} {offset : Vec} {d : Dense}
    (h : test a b c A offset T d = true) : ∃ y : Vec,
    let n := Matrix.det (columns (·+·) (·*·) a b c (offset+A.mulVec y))
    0 < n ∧ n ≤ T := by
  obtain ⟨y,hp,ht⟩ := verify_sound h
  exact ⟨y,by simpa only [orderNorm_val] using And.intro hp ht⟩

end CubicDenseCertificates
