import Squares.Cutoff
import Squares.IdentityTest

/-! A finite box in the transverse coordinates times completely free
integer directions. The section may be empty even for an inequality. -/

namespace Squares.One.Search.Cylinder
open Set
variable {K N : Type}

def first (z : K ⊕ N → ℤ) (i : K) := z (.inl i)
def second (z : K ⊕ N → ℤ) (i : N) := z (.inr i)

def slice [Fintype N] (a : K → ℤ) : Route N (K ⊕ N) :=
  Route.ofAdd (Sum.elim a) (by
    intro v w
    funext i
    cases i <;> simp)

def project (K N : Type) [Fintype K] [Fintype N] : Route (K ⊕ N) (K ⊕ N) :=
  Route.ofAdd (fun z => Sum.elim (first z) 0) (by
    intro v w
    funext i
    cases i <;> simp [first])

theorem rejoin (z : K ⊕ N → ℤ) : Sum.elim (first z) (second z) = z := by
  funext i
  cases i <;> rfl

def Plain (q : Cost (K ⊕ N)) := ∀ z, q z = q (Sum.elim (first z) 0)
def Bound (q : Cost (K ⊕ N)) (L : ℕ) := ∀ i : K, Clamped q (.inl i) L

abbrev Box (K : Type) (L : ℕ) := K → Set.Icc (-(L : ℤ)) (L : ℤ)

def level (q : Cost (K ⊕ N)) (bd : Bool) (L : ℕ) (v : Box K L) :=
  accepted bd (q (Sum.elim (fun i => v i) 0))

instance (q : Cost (K ⊕ N)) (bd : Bool) (L : ℕ) (v : Box K L) :
    Decidable (level q bd L v) := by unfold level; infer_instance

abbrev Good (q : Cost (K ⊕ N)) (bd : Bool) (L : ℕ) := {v // level q bd L v}

variable [Fintype N]

def embed {q : Cost (K ⊕ N)} {bd : Bool} {L : ℕ} (v : Good q bd L) :
    Route N (K ⊕ N) := slice (fun i => v.val i)

theorem sections {q : Cost (K ⊕ N)} (plain : Plain q) (bd : Bool) {L : ℕ} (limit : Bound q L) :
    (⋃ v : Good q bd L, (embed v) '' univ) = allowed q bd := by
  ext z
  rw [mem_iUnion]
  constructor
  · rintro ⟨v,w,_,rfl⟩
    change accepted bd (q (embed v w))
    rw [plain]
    exact v.property
  intro hz
  have lo : q z ≤ 0 := by
    cases bd
    · exact hz
    exact le_of_eq hz
  let a : Box K L := fun i => ⟨z (.inl i),abs_le.mp (limit i z lo)⟩
  have ha : level q bd L a := by
    change accepted bd (q (Sum.elim (first z) 0))
    rw [← plain]; exact hz
  exact ⟨⟨a,ha⟩,second z,trivial,rejoin z⟩

variable [Fintype K] [DecidableEq K] [DecidableEq N]

def recognize (q : Cost (K ⊕ N)) :
    Seek (Plain q ∧ ∃ L, Bound q L) :=
  let _ : Decidable (Plain q) := q.same (q.after (project K N))
  (Seek.check (Plain q)).both ((Supply.coded ℕ).some fun L =>
    Seek.all fun i => clamp q (.inl i) L)

def plan (q : Cost (K ⊕ N)) (bd : Bool) (h : Plain q ∧ ∃ L, Bound q L) :
    Plan (allowed q bd) :=
  let L := pickNat (P := Bound q) (fun m => Seek.all fun i => clamp q (.inl i) m) h.2
  let e : Good q bd L.val → Route N (K ⊕ N) := embed
  (Plan.cover (fun v => e v '' univ) (fun v =>
    (Plan.whole N).move (e v) (by
      intro x _ y _ he
      exact funext fun i => congrFun he (.inr i)) rfl)).congr (sections h.1 bd L.property)

end Squares.One.Search.Cylinder
