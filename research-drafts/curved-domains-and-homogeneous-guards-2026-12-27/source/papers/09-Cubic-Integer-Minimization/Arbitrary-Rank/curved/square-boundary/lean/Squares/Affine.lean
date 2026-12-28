import Squares.Cover
import Squares.OneSquare

/-! Affine changes preserve total-degree upper bounds and carry full paths. -/
noncomputable section
namespace Squares.One
open MvPolynomial

namespace Lattice
variable {J K : Type}
section
variable {R : Type} [CommRing R] (A : K → MvPolynomial J R)

def substitution (p : MvPolynomial K R) : MvPolynomial J R := eval₂Hom C A p

def point (z : J → R) : K → R := fun i => eval z (A i)

theorem substitute_eval (p : MvPolynomial K R) (z : J → R) :
    eval z (substitution A p) = eval (point A z) p := by
  unfold substitution
  induction p using induction_on with
  | C => simp
  | add _ _ h k => simp only [map_add,h,k]
  | mul_X _ _ h => simp only [map_mul,eval₂Hom_X',eval_X,h]; rfl

variable [IsDomain R]

theorem monomial_degree (ha : ∀ i, (A i).totalDegree ≤ 1) (u : K →₀ ℕ) (a : R) :
    (substitution A (monomial u a)).totalDegree ≤ (monomial u a).totalDegree := by
  unfold substitution
  apply induction_on_monomial (motive := fun p => (eval₂Hom C A p).totalDegree ≤ p.totalDegree)
  · intro b
    rw [eval₂Hom_C,totalDegree_C,totalDegree_C]
  intro p i hp
  by_cases hz : p = 0
  · simp [hz]
  rw [map_mul,eval₂Hom_X',totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add hp (ha i))

theorem substitution_degree (ha : ∀ i, (A i).totalDegree ≤ 1) (p : MvPolynomial K R) :
    (substitution A p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  unfold substitution
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro u hu
  apply (monomial_degree A ha u (p.coeff u)).trans
  exact (totalDegree_monomial_le _ _).trans (Finset.le_sup (f := fun v : K →₀ ℕ =>
    v.sum fun _ => id) hu)

end
variable (A : K → MvPolynomial J ℤ)

theorem maps_paths : MapsPaths (point A) := by
  intro v
  let φ := eval₂Hom (Int.castRingHom (Polynomial ℤ)) v
  refine ⟨fun i => φ (A i),fun n => ?_⟩
  funext i
  change Polynomial.eval n (φ (A i)) = eval (evalVec n v) (A i)
  generalize A i = p
  induction p using induction_on with
  | C => simp [φ]
  | add _ _ h k => simp only [map_add,Polynomial.eval_add,h,k]
  | mul_X _ _ h => simp only [map_mul,Polynomial.eval_mul,h]; simp [φ,evalVec]

theorem affine_image {D : Set (J → ℤ)} (f : MvPolynomial K ℤ)
    (inj : Function.Injective (point A))
    (h : Resolved D (fun z => eval z (substitution A f))) :
    Resolved (point A '' D) (fun z => eval z f) :=
  h.image inj (maps_paths A) (substitute_eval A f)

end Lattice
end Squares.One
