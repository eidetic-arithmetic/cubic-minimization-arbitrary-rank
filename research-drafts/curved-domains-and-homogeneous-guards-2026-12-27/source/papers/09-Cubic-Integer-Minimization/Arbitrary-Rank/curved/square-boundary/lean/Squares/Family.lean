import Squares.Differences
import Squares.CoverData
import Squares.Global

/-!
Executable family operations, including the polynomial change of basis.
All occurrences of 'poly' or 'spec' in executable definitions are in
proofs, never in the computational data.
-/

namespace Squares.One.Search
open Polynomial Filter

noncomputable def Curve.poly (a : Curve) := Classical.choose a.ok

@[simp] theorem Curve.eval_poly (a : Curve) (x : ℤ) : eval x a.poly = a x :=
  ((Classical.choose_spec a.ok).2 x).symm

theorem poly_ext {p q : ℤ[X]} (h : ∀ x, eval x p = eval x q) : p = q :=
  eq_of_infinite_eval_eq _ _ (by simpa [h] using (Set.infinite_univ : (Set.univ : Set ℤ).Infinite))

@[simp] theorem Curve.poly_ofPoly (p : ℤ[X]) : (Curve.ofPoly p).poly = p :=
  poly_ext fun x => by simp

structure Family (I : Type) where
  G : I → I → Curve
  b : I → Curve
  c : Curve
  symm : ∀ i j x, G i j x = G j i x

namespace Family
open Curve
variable {I : Type} (F : Family I)

noncomputable def spec : Problem I where
  H := Matrix.of fun i j => (F.G i j).poly
  b i := (F.b i).poly
  c := F.c.poly
  d := 1
  symm i j := poly_ext fun x => by simp [F.symm i j]
  pos := one_pos

def onLine (a : Curve) : Family I where
  G i j := (F.G i j).subst a
  b i := (F.b i).subst a
  c := F.c.subst a
  symm i j x := F.symm i j (a x)

def row (x : ℤ) := fun i j => F.G i j x
def priceAt (x : ℤ) := fun i => F.b i x

variable [Fintype I]

def val (x : ℤ) := value (F.row x) (F.priceAt x) (F.c x)

def Low (M : ℤ) := ∀ x ≥ M, ∀ z, 0 ≤ F.val x z
def Good := F.Low 0

@[simp] theorem onLine_val (a : Curve) (x : ℤ) : (F.onLine a).val x = F.val (a x) := rfl

@[simp] theorem spec_val (x : ℤ) (z : I → ℤ) : F.spec.val x z = F.val x z := by
  simp [spec,Problem.val,cost,val,row,priceAt,value]

def read (x : Curve) (z : I → Curve) : Curve :=
  total (fun i => total fun j => (F.G i j).subst x * z i * z j) +
    k 2 * total (fun i => (F.b i).subst x * z i) + F.c.subst x

@[simp] theorem eval_read (x : Curve) (z : I → Curve) (t : ℤ) :
    F.read x z t = F.val (x t) (fun i => z i t) := rfl

def inner (u v : I → Curve) : Curve :=
  total fun i => total fun j => F.G i j * u i * v j

theorem inner_comm (u v : I → Curve) (x : ℤ) : F.inner u v x = F.inner v u x := by
  simp only [inner,total_run,prod_run]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [F.symm j i]
  ring

def grid (v : I → I → Curve) (r : I → ℤ) : Family I where
  G i j := F.inner (v i) (v j)
  b i := F.inner (fun j => k (r j)) (v i) + total fun j => F.b j * v i j
  c := F.read var (fun j => k (r j))
  symm _ _ := F.inner_comm _ _

noncomputable def frame (v : I → I → Curve) := fun i j => (v i j).poly

theorem grid_H (v : I → I → Curve) (r : I → ℤ) :
    (F.grid v r).spec.H = gram F.spec.H (frame v) := by
  funext i j
  apply poly_ext
  intro x
  simp [spec,grid,inner,gram,frame,pair,eval_finsetSum]

theorem grid_b (v : I → I → Curve) (r : I → ℤ) :
    (F.grid v r).spec.b = translated F.spec.H F.spec.b 1 r (frame v) := by
  funext i
  apply poly_ext
  intro x
  simp [spec,grid,translated,embed,inner,frame,pair,plin,eval_finsetSum]

theorem grid_val (v : I → I → Curve) (r : I → ℤ) (x : ℤ) (y : I → ℤ) :
    (F.grid v r).val x y = F.val x (atGrid r (frame v) x y) := by
  rw [← spec_val,← spec_val,Problem.val,Problem.val,grid_H,grid_b,
    grid_cost F.spec.symm]
  have e : eval x (F.grid v r).spec.c = F.spec.val x r := by
    rw [spec_val]
    exact Curve.eval_poly _ _
  rw [e,Problem.val]
  simp only [show F.spec.d = 1 from rfl,show (F.grid v r).spec.d = 1 from rfl]
  ring

variable [DecidableEq I]

def pin (i : I) (s : Curve) : Family (Rest i) where
  G j k := F.G j k
  b j := F.b j + s * F.G i j
  c := F.G i i*s*s + k 2 * F.b i*s + F.c
  symm j k := F.symm j k

theorem pin_val (i : I) (s : Curve) (x : ℤ) (z : Rest i → ℤ) :
    (F.pin i s).val x z = F.val x (fill i (s x) z) := by
  rw [val,val,split_value (H := F.row x) (fun j k => F.symm j k x) _ _ i,fill_at,cut_fill]
  rfl

end Family
end Squares.One.Search
