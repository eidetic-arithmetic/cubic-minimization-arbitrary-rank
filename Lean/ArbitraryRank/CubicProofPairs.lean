import CubicProofRow

/-! Uniform quantification over distinct indices of a row and over pairs of its linear forms. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {m s r : A → ℕ}

theorem distinct {i k : ∀ p, Fin (count (r p))}
    (hr : Knows A r) (hi : Idx i) (hk : Idx k) :
    Says D A (fun p => i p ≠ k p) :=
  (Shape.Slot.same (s := Shape.fin (countKnown hr)) (i := i) (k := k) hi hk).no

theorem eachPair (hr : Knows A r) {P : (p : A) → Fin (count (r p)) → Fin (count (r p)) → Prop}
    (h : ∀ {B : Context} (j : Pull D B A) (i k : (p : B) → Fin (count (r (j p)))),
      Idx i → Idx k → Says D B (fun p => P (j p) (i p) (k p))) :
    Says D A (fun p => ∀ i k, i ≠ k → P p i k) := by
  refine Says.each (countKnown hr) ?_
  intro B j i hi
  refine Says.each (j.known (countKnown hr)) ?_
  intro C t k hk
  let u := j.thenDo t
  exact (distinct (i := fun p => i (t p)) (k := k) (u.known hr) (t.known hi) hk).imp
    (h u _ k (t.known hi) hk)

theorem fullProgram (D : Dialect) (hr : Knows A r) (m : A → ℕ) :
    Says D A (fun p => Nonempty (readRow D (m p) (r p)).I) := by
  refine (Expr.nat (D := D) (countKnown hr)).pos.congr ?_
  intro p
  change (0 : ℝ*) < (count (r p) : ℝ*) ↔ Nonempty (Fin (count (r p)))
  rw [Nat.cast_pos,Fin.pos_iff_nonempty]

theorem nonzeroProgram (D : Dialect) (hr : Knows A r) (m : A → ℕ) :
    Says D A (fun p => ∀ i, (readRow D (m p) (r p)).a i ≠ 0) := by
  refine Says.each (countKnown hr) ?_
  intro B j i hi
  exact (coeffProgram (j.known hr) (i := i) hi).ne Expr.zero

#print axioms eachPair
#print axioms fullProgram
#print axioms nonzeroProgram
end CubicMin.Machine.Powers
