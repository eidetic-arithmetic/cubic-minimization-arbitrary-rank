import Squares.Whole
import Squares.Columns

/-! Finite covers and the transport of a plan across a verified
integer coordinate change. Empty lists of charts are permitted. -/

namespace Squares.One.Search
open Set
variable {I J K : Type}

def Plan.congr {D E : Set (I → ℤ)} (P : Plan D) (e : D = E) : Plan E where
  inhabited := by let _ := P.inhabited; exact decidable_of_iff D.Nonempty (by rw [e])
  test F strict := (P.test F strict).iff (by rw [e])

def Plan.cover [Fintype K] (U : K → Set (I → ℤ)) (P : ∀ k, Plan (U k)) :
    Plan (⋃ k, U k) where
  inhabited := by
    let _ : ∀ k, Decidable (U k).Nonempty := fun k => (P k).inhabited
    exact decidable_of_iff (∃ k, (U k).Nonempty) (by simp)
  test F strict :=
    (Seek.all fun k => (P k).test F strict).iff (by
      have e := nice_union (strict := strict) (finite_univ (α := K)) U F.run
      simpa using e.symm)

def Plan.restore [Fintype J] {D : Set (J → ℤ)} {E : Set (I → ℤ)} (P : Plan D)
    (M : Columns J I) (ok : Function.Bijective (Columns.act M))
    (e : ∀ z, z ∈ D ↔ Columns.act M z ∈ E) : Plan E :=
  P.move (Columns.route M) ok.1.injOn (by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (e v).mp hv
    intro hz
    obtain ⟨v,rfl⟩ := ok.2 z
    exact ⟨v,(e v).mpr hz,rfl⟩)

def pickNat {P : ℕ → Prop} (t : ∀ n, Seek (P n)) (h : ∃ n, P n) : {n // P n} :=
  let s := Supply.coded ℕ
  let ready := ((s.some t).live h).exists
  let n := Nat.find ready
  have ok : ∃ k, (t k).trial n = true := by
    let _ := s.finite n
    obtain ⟨i,hi⟩ := of_decide_eq_true (Nat.find_spec ready)
    exact ⟨s.get n i,hi⟩
  ⟨Nat.find ok,(t _).safe n (Nat.find_spec ok)⟩

def pickFrame [Fintype I] [DecidableEq I] [Encodable I]
    [Fintype J] [DecidableEq J] [Encodable J] {P : Columns J I → Prop}
    (t : ∀ M, Seek (P M)) (h : ∃ M, P M) : {M // P M} :=
  let s := Columns.supply J I
  let _ : ∀ n, Encodable (s.Idx n) := fun n =>
    (inferInstance : Encodable (J → I → Fin (n+1)))
  s.pick t h

end Squares.One.Search
