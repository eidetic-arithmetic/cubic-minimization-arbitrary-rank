import Squares.SquareBasis

/-! Detect a square after a full unimodular change of coordinates. -/

namespace Squares.One.Search.Parabolic
open Columns Cubic
variable {I : Type} [Fintype I] [DecidableEq I] (q : Cost I)

omit [DecidableEq I] in
theorem dimension (h : ∃ n M, Valid q n M) :
    ∃ M, Valid q (Fintype.card I - 2) M := by
  obtain ⟨n,M,h⟩ := h
  have e := equal_card h.1
  rw [count] at e
  rw [show Fintype.card I - 2 = n by omega]
  exact ⟨M,h⟩

def useFrame (bd : Bool) {n : ℕ} (M : Columns (Var (Fin n)) I)
    (h : Valid q n M) : Plan (allowed q bd) :=
  (plan (q.after (route M)) bd h.2).restore M h.1 (fun _ => Iff.rfl)

def verify (n : ℕ) (M : Columns (Var (Fin n)) I) : Seek (Valid q n M) :=
  ((Seek.check (Fits (q.after (route M)))).both (reversible M)).iff and_comm

def solve [Encodable I] (bd : Bool) (h : ∃ n M, Valid q n M) :
    Plan (allowed q bd) :=
  let M := pickFrame (P := Valid q (Fintype.card I - 2)) (verify q _) (dimension q h)
  useFrame q bd M.val M.property

def guard [Encodable I] (Q : Guard I) (h : ¬Q.Static) (nz : ¬∀ z, Q.image z = 0)
    (hr : Module.finrank ℚ Q.A.range ≤ 1) (bd : Bool) : Plan (Q.region bd) :=
  (solve _ bd (complete h nz hr)).congr (allowed_eq Q bd)

end Squares.One.Search.Parabolic
