import Squares.CylinderBasis

/-!
Compute the transverse box, the kernel basis and all the feasible charts.
Only square changes between lattices of equal rank need to be enumerated.
-/

namespace Squares.One.Search
open Set Columns
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

omit [DecidableEq I] in
theorem Columns.equal_card {M : Columns J I} (h : Function.Bijective (act M)) :
    Fintype.card J = Fintype.card I := by
  simpa only [Module.finrank_pi] using (LinearEquiv.ofBijective (act M) h).finrank_eq

namespace Cylinder
variable (q : Cost I)

abbrev Shape (I : Type) [Fintype I] (k : ℕ) := Fin k ⊕ Fin (Fintype.card I - k)

def verify (k : ℕ) (M : Columns (Shape I k) I) :
    Seek (Valid q k (Fintype.card I - k) M) :=
  (reversible M).both (recognize (q.after (route M)))

def find (k : ℕ) : Seek (∃ M, Valid q k (Fintype.card I - k) M) :=
  if h : k ≤ Fintype.card I then (supply (Shape I k) I).some (verify q k)
  else (Seek.check False).iff (by
    refine ⟨False.elim,?_⟩
    rintro ⟨M,u,_⟩
    have hc := equal_card u
    simp only [Fintype.card_sum,Fintype.card_fin] at hc
    omega)

omit [DecidableEq I] in
theorem dimension (h : ∃ k n M, Valid q k n M) :
    ∃ k M, Valid q k (Fintype.card I - k) M := by
  obtain ⟨k,n,M,h⟩ := h
  have hc := equal_card h.1
  simp only [Fintype.card_sum,Fintype.card_fin] at hc
  refine ⟨k,?_⟩
  rw [show Fintype.card I - k = n by omega]
  exact ⟨M,h⟩

def useFrame (bd : Bool) {k n : ℕ} (M : Columns (Fin k ⊕ Fin n) I)
    (h : Valid q k n M) : Plan (allowed q bd) :=
  (plan (q.after (route M)) bd h.2).restore M h.1 (fun _ => Iff.rfl)

def useDimension [Encodable I] (bd : Bool) {k : ℕ}
    (h : ∃ M, Valid q k (Fintype.card I - k) M) : Plan (allowed q bd) :=
  let M := pickFrame (J := Shape I k) (I := I)
    (P := Valid q k (Fintype.card I - k)) (verify q k) h
  useFrame q bd M.val M.property

def solve [Encodable I] (bd : Bool) (h : ∃ k n M, Valid q k n M) :
    Plan (allowed q bd) :=
  let k := pickNat (find q) (dimension q h)
  useDimension q bd k.property

end Cylinder

def staticPlan [Encodable I] (Q : Guard I) (h : Q.Static) (bd : Bool) :
    Plan (Q.region bd) :=
  (Cylinder.solve _ bd (Cylinder.complete h)).congr (allowed_eq Q bd)

end Squares.One.Search
