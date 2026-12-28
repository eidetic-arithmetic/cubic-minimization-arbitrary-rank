import Squares.Halfspace

/-!
A rational convex quadratic on lattice coordinates. A vanishing linear
price on the rational kernel gives only finitely many transverse levels
in every rank. No diagonalization or positive eigenvalue estimate is needed.
-/
noncomputable section
namespace Squares.One
open Set Squares.One.Lattice

structure Guard (I : Type) where
  A : Form (I → ℚ)
  b : Price (I → ℚ)
  c : ℚ
  sym : Form.Sym A
  psd : Form.Nonneg A

namespace Guard
variable {I : Type} (Q : Guard I)

def val (x : I → ℚ) := Q.A x x + Q.b x + Q.c

def region (bd : Bool) := {z : I → ℤ |
  if bd then Q.val (castGrid z) = 0 else Q.val (castGrid z) ≤ 0}

def image : (I → ℤ) →ₗ[ℤ] Price (I → ℚ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun z => Q.A (castGrid z)
      map_zero' := by rw [show castGrid (0 : I → ℤ) = 0 by funext; simp [castGrid],map_zero]
      map_add' := fun x y => by
        rw [show castGrid (x+y) = castGrid x + castGrid y by funext; simp [castGrid],map_add] }

def restrict (l : Price (I → ℚ)) : Charge I :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun z => l (castGrid z)
      map_zero' := by rw [show castGrid (0 : I → ℤ) = 0 by funext; simp [castGrid],map_zero]
      map_add' := fun x y => by
        rw [show castGrid (x+y) = castGrid x + castGrid y by funext; simp [castGrid],map_add] }

def Static := ∀ v, Q.A v = 0 → Q.b v = 0

variable {Q} {bd : Bool}

theorem Static.same (h : Q.Static) {x y : I → ℤ} (e : Q.image y = Q.image x) :
    Q.val (castGrid y) = Q.val (castGrid x) := by
  change Q.A (castGrid y) = Q.A (castGrid x) at e
  have eq := h (castGrid y - castGrid x) (by rw [map_sub,e,sub_self])
  rw [map_sub,sub_eq_zero] at eq
  unfold val
  rw [eq,e,Q.sym (castGrid x) (castGrid y),e]

theorem price_bound {x v p : I → ℚ} (he : Q.A p = Q.b) (hx : Q.val x ≤ 0) :
    |Q.A x v| ≤ (Q.A v v + |Q.b v| + Q.A p p/4 - Q.c)/2 := by
  have bounds (w : I → ℚ) :
      0 ≤ 2*Q.A x w + Q.A w w + Q.b w + Q.A p p/4 - Q.c := by
    have lo := Q.psd (x + w + (1/2 : ℚ) • p)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      Q.sym w x,Q.sym x p,Q.sym w p,he] at lo
    unfold val at hx
    rw [he]
    linarith only [lo,hx]
  have k := bounds (-v)
  simp only [map_neg,LinearMap.neg_apply,neg_neg] at k
  exact abs_le.mpr ⟨by linarith only [bounds v,le_abs_self (Q.b v)],
    by linarith only [k,neg_le_abs (Q.b v)]⟩

variable [Fintype I]

theorem Static.finite (h : Q.Static) (bd : Bool) : (Q.image '' Q.region bd).Finite := by
  obtain ⟨p,hp⟩ := Q.sym.solve h
  let e := Pi.basisFun ℚ I
  let L := fun i => restrict (Q.A (e i))
  have fin (i : I) : (L i '' Q.region bd).Finite := by
    apply discrete (B := (Q.A (e i) (e i) + |Q.b (e i)| + Q.A p p/4 - Q.c)/2)
    intro z hz
    have low : Q.val (castGrid z) ≤ 0 := by
      cases bd
      · exact hz
      exact le_of_eq hz
    change |Q.A (e i) (castGrid z)| ≤ _
    rw [Q.sym]
    exact price_bound hp low
  apply Set.Finite.of_injOn (f := fun l : Price (I → ℚ) => fun i => l (e i))
    (t := univ.pi (fun i => L i '' Q.region bd)) _ _ (Set.Finite.pi fin)
  · rintro _ ⟨z,hz,rfl⟩ i _
    exact ⟨z,hz,Q.sym _ _⟩
  intro a _ b _ he
  exact e.ext (fun i => congrFun he i)

theorem static_case (h : Q.Static) {f : MvPolynomial I ℤ} (hf : f.totalDegree ≤ 3) (bd : Bool) :
    Resolved (Q.region bd) (fun z => MvPolynomial.eval z f) := by
  apply levels hf Q.image (h.finite bd)
  intro x hx y he
  simp only [region,mem_ofPred_eq,h.same he]
  exact hx

end Guard
end Squares.One
