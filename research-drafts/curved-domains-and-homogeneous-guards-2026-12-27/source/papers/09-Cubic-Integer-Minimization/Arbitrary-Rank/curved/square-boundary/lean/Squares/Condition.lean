import Squares.Coordinate

/-!
Conditioning on one optimal integer entry. The reduced problem has a
principal matrix, and the updated linear part still has one constant
denominator on the whole branch.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter

variable {I R : Type} [DecidableEq I]

abbrev Rest (i : I) := {j : I // j ≠ i}

def cut (i : I) (v : I → R) : Rest i → R := fun j => v j

def fill (i : I) (s : R) (v : Rest i → R) (j : I) : R :=
  if h : j = i then s else v ⟨j,h⟩

@[simp] theorem fill_at (i : I) (s : R) (v : Rest i → R) : fill i s v i = s := by
  simp [fill]

@[simp] theorem cut_fill (i : I) (s : R) (v : Rest i → R) : cut i (fill i s v) = v := by
  funext j
  simp [cut,fill,j.property]

def minor (i : I) (G : Matrix I I ℤ[X]) : Matrix (Rest i) (Rest i) ℤ[X] :=
  G.submatrix Subtype.val Subtype.val

def revised (i : I) (G : Matrix I I ℤ[X]) (b : I → ℤ[X])
    (d D : ℤ) (p : ℤ[X]) (j : Rest i) := C D * b j + C d * p * G i j

omit [DecidableEq I] in
theorem price_revised (i : I) (G : Matrix I I ℤ[X]) (b : I → ℤ[X])
    {d D : ℤ} (hd : 0 < d) (hD : 0 < D) {p : ℤ[X]} {x s : ℤ} (he : D*s = eval x p) :
    price (revised i G b d D p) (d*D) x =
      fun j : Rest i => price b d x j + (s : ℚ) * atQ G x i j := by
  funext j
  have nd : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have nD : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [price,revised,atQ,eval_add,eval_mul,eval_C,← he,Int.cast_add,Int.cast_mul]
  field_simp

variable [Fintype I]

theorem bil_split [Field R] (A : I → I → R) (h : ∀ j k, A j k = A k j) (v : I → R)
    (i : I) : bil A v v =
      A i i * v i * v i + 2 * ∑ j : Rest i, A i j * v i * v j +
        bil (fun j k : Rest i => A j k) (cut i v) (cut i v) := by
  unfold bil
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,Fintype.sum_eq_add_sum_subtype_ne _ i]
  have e (j : Rest i) :
      ∑ k, A j k * v j * v k = A i j * v i * v j + ∑ k : Rest i, A j k * v j * v k := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i,h j i]
    ring
  simp only [e,Finset.sum_add_distrib,cut]
  ring

theorem quad_split [Field R] (A : I → I → R) (h : ∀ j k, A j k = A k j)
    (b v : I → R) (i : I) : quad A b 0 v =
      A i i * v i * v i + 2*b i*v i +
      quad (fun j k : Rest i => A j k) (fun j => b j + v i * A i j) 0 (cut i v) := by
  unfold quad lin
  rw [bil_split A h v i,Fintype.sum_eq_add_sum_subtype_ne _ i]
  have e (j : Rest i) :
      (b j + v i * A i j) * cut i v j = b j * v j + A i j * v i * v j := by
    unfold cut
    ring
  simp only [e,Finset.sum_add_distrib]
  ring

theorem condition_cost {G : Matrix I I ℤ[X]} (hs : ∀ j k, G j k = G k j)
    (b : I → ℤ[X]) {d D : ℤ} (hd : 0 < d) (hD : 0 < D) {p : ℤ[X]} {x : ℤ}
    (i : I) (z : I → ℤ) (he : D*z i = eval x p) :
    quad (atQ G x) (price b d x) 0 (fun j => (z j : ℚ)) =
      atQ G x i i * z i * z i + 2*price b d x i*z i +
      quad (atQ (minor i G) x) (price (revised i G b d D p) (d*D) x) 0
        (fun j => (↑(cut i z j : ℤ) : ℚ)) := by
  have s : ∀ j k, atQ G x j k = atQ G x k j := by
    intro j k
    unfold atQ
    rw [hs j k]
  rw [price_revised i G b hd hD he]
  exact quad_split _ s _ _ i

theorem Optimal.condition {G : Matrix I I ℤ[X]} {b : I → ℤ[X]} {d D x : ℤ} {z : I → ℤ}
    (hz : Optimal G b d x z) (hs : ∀ j k, G j k = G k j) (hd : 0 < d) (hD : 0 < D)
    (i : I) {p : ℤ[X]} (he : D*z i = eval x p) :
    Optimal (minor i G) (revised i G b d D p) (d*D) x (cut i z) := by
  intro w
  have he' : D*fill i (z i) w i = eval x p := by rwa [fill_at]
  have h := hz (fill i (z i) w)
  rw [condition_cost hs b hd hD i z he, condition_cost hs b hd hD i _ he',
    cut_fill,fill_at] at h
  exact le_of_add_le_add_left h

end Squares.One
