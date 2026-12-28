import Squares.Seek
import Mathlib.Logic.Encodable.Pi

/-!
Extracting actual data from a successful search. Only a finite-stage
index needs an encoding. The candidate itself can contain functions.
-/

namespace Squares.One.Search
variable {α : Type}

def finitePick [Fintype α] [Encodable α] (P : α → Prop) [DecidablePred P]
    (h : ∃ a, P a) : {a // P a} :=
  let _ := LinearOrder.lift' (Encodable.encode : α → ℕ) Encodable.encode_injective
  let U := Finset.univ.filter P
  have hu : U.Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  ⟨U.min' hu,(Finset.mem_filter.mp (U.min'_mem hu)).2⟩

def Supply.pick (s : Supply α) [∀ n, Encodable (s.Idx n)]
    {P : α → Prop} (f : ∀ a, Seek (P a)) (h : ∃ a, P a) : {a // P a} :=
  let ready := ((s.some f).live h).exists
  let n := Nat.find ready
  let _ := s.finite n
  have ok : ∃ i, (f (s.get n i)).trial n = true := of_decide_eq_true (Nat.find_spec ready)
  let i := finitePick _ ok
  ⟨s.get n i.val,(f _).safe n i.property⟩

end Squares.One.Search
