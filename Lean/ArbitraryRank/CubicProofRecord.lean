import CubicProofDerivation
import CubicProofCodes

/-! A record carries two spaces, one sign system and three bounds. An arbitrary prefix permits a topological ordering of any finite derivation. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



def slot (r i : ℕ) := fieldAt r.unpair.2 i
def make (pad v u s b t c : ℕ) := Nat.pair pad (Encodable.encode [v,u,s,b,t,c])

theorem make_large (P : Book) (v u s b t c : ℕ) :
    ∃ r : ℕ, (∀ i ∈ P, i < r) ∧ slot r 0 = v ∧ slot r 1 = u ∧
      slot r 2 = s ∧ slot r 3 = b ∧ slot r 4 = t ∧ slot r 5 = c := by
  let n := P.sup id + 1
  refine ⟨make n v u s b t c,?_,?_⟩
  · intro i hi
    have ht : i ≤ P.sup id := Finset.le_sup (f := id) hi
    exact lt_of_lt_of_le (Nat.lt_succ_of_le ht) (Nat.left_le_pair _ _)
  simp only [slot,fieldAt,make,Nat.unpair_pair,fieldList_encode]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {m : ℕ} {D : Dialect} {P Q : Book} {v : ℕ} {y : Space (Fin m)}
  {M : Op (Fin m)}

def Cites (D : Dialect) (P : Book) (v : ℕ) (y : Space (Fin m)) :=
  ∃ r ∈ P, slot r 0 = v ∧ (readSystem D m (slot r 2)).polynomial y

theorem Cites.mono (h : Cites D P v y) (hq : P ⊆ Q) : Cites D Q v y := by
  obtain ⟨r,hr,hh⟩ := h
  exact ⟨r,hq hr,hh⟩

def Negative (M : Op (Fin m)) (v : ℕ) (s : PowerSystem (Fin m)) :=
  ∀ x, ZedV x → x ∈ plane m v → ¬s.Pass (M x)

def TrueAt (D : Dialect) (M : Op (Fin m)) (r : ℕ) :=
  Negative M (slot r 0) (readSystem D m (slot r 2))

def Sound (D : Dialect) (M : Op (Fin m)) (P : Book) := ∀ r ∈ P, TrueAt D M r

theorem Sound.reject (h : Sound D M P) {x} (hz : ZedV x) (hx : x ∈ plane m v)
    (hc : Cites D P v (exponentiate (M x))) : False := by
  obtain ⟨r,hr,rfl,hc⟩ := hc
  exact h r hr x hz hx ((PowerSystem.polynomial_exp ..).mp hc)

theorem by_induction {T : Rule}
    (step : ∀ P r, Sound D M P → T P r → TrueAt D M r)
    (h : Verified T P) : Sound D M P := by
  intro r hr
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    refine step _ _ ?_ (h r hr)
    intro i hi
    obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
    exact ih _ hl hi

#print axioms make_large
#print axioms Sound.reject
#print axioms by_induction
end CubicMin.Machine.Powers
