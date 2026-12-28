import Squares.HalfBasis
import Squares.StaticPlan

/-! Compute the affine chart and use the unrestricted or half-line
tests. Comparisons are in the original lattice coordinates. -/

namespace Squares.One.Search.Half
open Columns
variable {I : Type} [Fintype I] [DecidableEq I] (q : Cost I)

omit [DecidableEq I] in
theorem dimension (h : ∃ n M, Valid q n M) :
    ∃ M, Valid q (Fintype.card I - 1) M := by
  obtain ⟨n,M,h⟩ := h
  have e := equal_card h.1
  simp only [Fintype.card_option,Fintype.card_fin] at e
  rw [show Fintype.card I - 1 = n by omega]
  exact ⟨M,h⟩

def useFrame (bd : Bool) {n : ℕ} (M : Columns (Option (Fin n)) I)
    (h : Valid q n M) : Plan (allowed q bd) :=
  let r := q.after (route M)
  (plan (Fin n) bd (r 0) (depth r) h.2.1).restore M h.1 (by
    intro z
    change accepted bd (r 0 - depth r*z none) ↔ accepted bd (r z)
    rw [← normal_val]
    exact iff_of_eq (congrArg (accepted bd) (h.2.2 z).symm))

def verify (n : ℕ) (M : Columns (Option (Fin n)) I) : Seek (Valid q n M) :=
  ((Seek.check (Fits (q.after (route M)))).both (reversible M)).iff and_comm

def solve [Encodable I] (bd : Bool) (h : ∃ n M, Valid q n M) :
    Plan (allowed q bd) :=
  let M := pickFrame (P := Valid q (Fintype.card I - 1)) (verify q _) (dimension q h)
  useFrame q bd M.val M.property

def guard [Encodable I] (Q : Guard I) (h : ¬Q.Static) (zero : ∀ z, Q.image z = 0)
    (bd : Bool) : Plan (Q.region bd) :=
  (solve _ bd (complete h zero)).congr (allowed_eq Q bd)

end Squares.One.Search.Half
