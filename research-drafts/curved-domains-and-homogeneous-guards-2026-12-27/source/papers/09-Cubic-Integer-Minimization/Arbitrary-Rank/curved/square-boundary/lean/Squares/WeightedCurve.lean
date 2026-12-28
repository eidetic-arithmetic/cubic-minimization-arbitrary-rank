import Squares.WeightedImages
import Squares.SectionDegree

/-! An integral polynomial price and a fixed circuit solution give an
integral polynomial point on the distinguished quadratic lift. -/
noncomputable section
namespace Squares.One
open Joint Polynomial
variable {I : Type} {d : ℕ}

def LiftBase.curve (L : LiftBase I) (x m : ℤ[X]) (i : I) :=
  C (L.o i) + x*C (L.u i) + m*C (L.v i) + x^2*C (L.p i) + m^2*C (L.q i)

theorem LiftBase.curve_eval (L : LiftBase I) (x m : ℤ[X]) (y : ℤ) :
    evalVec y (L.curve x m) = L.atPair (eval y x) (eval y m) := by
  funext i
  simp [evalVec,curve,atPair]

def constants (a : Fin d → ℤ) : Fin d → ℤ[X] := fun i => C (a i)

theorem code_eval (p : ℤ[X]) (a : Fin d → ℤ) (y : ℤ) (j : ℕ) :
    eval y (code p (constants a) j) = code (eval y p) a j := by
  by_cases hj : d ≤ j
  · simp [code_last _ _ _ hj]
  have h : j < d := by omega
  let k : Fin d := ⟨j,h⟩
  rw [show j = k.val from rfl,code_fin,code_fin,eval_add,eval_mul,code_eval p a y (j+1)]
  simp [constants,k]
termination_by d-j

theorem exact_eval (p : ℤ[X]) (a : Fin d → ℤ) (y : ℤ) (i : Coord d) :
    eval y (pack (exactPoint p (constants a)) i) = pack (exactPoint (eval y p) a) i := by
  have he (j) : eval y (entries (constants a) j) = entries a j := by
    cases j <;> simp [entries,constants]
  have hf (i) : eval y (Squares.fill p (constants a) i) = Squares.fill (eval y p) a i := by
    cases i <;> simp only [Squares.fill,eval_mul,he,code_eval]
  cases i <;> simp [pack,exactPoint,products,code_eval,hf]

namespace Readings
variable {D : Set (I → ℤ)} (S : Readings D)

def curve (x : ℤ[X]) (a : Fin d → ℤ) :=
  let p := C S.N*x
  write (S.L.curve x (x*code p (constants a) 1)) x (exactPoint p (constants a))

theorem curve_eval (x : ℤ[X]) (a : Fin d → ℤ) (y : ℤ) :
    evalVec y (S.curve x a) = S.solution (eval y x) a (fun _ => 0) := by
  funext i
  rcases i with i | i
  · have h := congrFun (S.L.curve_eval x (x*code (C S.N*x) (constants a) 1) y) i
    rw [eval_mul,code_eval,eval_mul,eval_C] at h
    exact h
  change eval y (if i.val = .x then x else pack (exactPoint (C S.N*x) (constants a)) i.val) =
    (if i.val = .x then eval y x else pack (exactPoint (S.N*eval y x) a) i.val)
  split
  · rfl
  rw [exact_eval,eval_mul,eval_C]

end Readings
end Squares.One
