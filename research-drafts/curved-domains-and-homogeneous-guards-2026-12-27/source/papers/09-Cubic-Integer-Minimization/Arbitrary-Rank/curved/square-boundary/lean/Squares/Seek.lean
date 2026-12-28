import Squares.Eventual
import Mathlib.Order.Filter.Finite

/-!
Executable bounded trials for semidecisions. A positive trial is always
sound. For a true proposition all sufficiently late trials are positive.
Two complementary searches therefore give a terminating decision.
-/

namespace Squares.One.Search
open Filter

structure Seek (p : Prop) where
  trial : ℕ → Bool
  safe : ∀ n, trial n = true → p
  live : p → ∀ᶠ n in atTop, trial n = true

namespace Seek
variable {p q : Prop} {α : Type}

def iff (s : Seek p) (h : p ↔ q) : Seek q :=
  ⟨s.trial,fun n e => h.mp (s.safe n e),fun e => s.live (h.mpr e)⟩

def check (p : Prop) [Decidable p] : Seek p :=
  ⟨fun _ => decide p, fun _ => of_decide_eq_true,
    fun e => Eventually.of_forall fun _ => decide_eq_true e⟩

def both (s : Seek p) (t : Seek q) : Seek (p ∧ q) :=
  ⟨fun n => s.trial n && t.trial n, fun n h =>
    ⟨s.safe n (Bool.and_eq_true_iff.mp h).1,t.safe n (Bool.and_eq_true_iff.mp h).2⟩,
   fun h => ((s.live h.1).and (t.live h.2)).mono fun _ e => Bool.and_eq_true_iff.mpr e⟩

def either (s : Seek p) (t : Seek q) : Seek (p ∨ q) :=
  ⟨fun n => s.trial n || t.trial n, fun n h =>
    (Bool.or_eq_true_iff.mp h).imp (s.safe n) (t.safe n),
   fun h => h.elim
    (fun e => (s.live e).mono fun _ a => Bool.or_eq_true_iff.mpr (.inl a))
    (fun e => (t.live e).mono fun _ a => Bool.or_eq_true_iff.mpr (.inr a))⟩

def all [Fintype α] {P : α → Prop} (s : ∀ x, Seek (P x)) : Seek (∀ x, P x) :=
  ⟨fun n => decide (∀ x, (s x).trial n = true), fun n h x =>
    (s x).safe n ((of_decide_eq_true h) x), fun h =>
      (eventually_all.mpr fun x => (s x).live (h x)).mono fun _ => decide_eq_true⟩

def any [Fintype α] {P : α → Prop} (s : ∀ x, Seek (P x)) : Seek (∃ x, P x) where
  trial n := decide (∃ x, (s x).trial n = true)
  safe n h := by
    obtain ⟨x,hx⟩ := of_decide_eq_true h
    exact ⟨x,(s x).safe n hx⟩
  live h := by
    obtain ⟨x,hx⟩ := h
    exact ((s x).live hx).mono fun _ e => decide_eq_true ⟨x,e⟩

def decideBy (s : Seek p) (t : Seek (¬p)) : Decidable p :=
  let u := s.either t
  let ex := (u.live (Classical.em p)).exists
  let n := Nat.find ex
  if h : s.trial n = true then .isTrue (s.safe n h)
  else .isFalse (t.safe n ((Bool.or_eq_true_iff.mp (Nat.find_spec ex)).resolve_left h))

end Seek

/-- Each finite stage has explicit indices. No enumeration of an arbitrary
finite type by a noncomputable equivalence is needed. -/
structure Supply (α : Type) where
  Idx : ℕ → Type
  finite : ∀ n, Fintype (Idx n)
  get : ∀ n, Idx n → α
  covers : ∀ a, ∀ᶠ n in atTop, ∃ i, get n i = a

namespace Supply
variable {α β I : Type}

def coded (α : Type) [Encodable α] [Inhabited α] : Supply α where
  Idx n := Fin (n+1)
  finite _ := inferInstance
  get _ i := (Encodable.decode i.val : Option α).getD default
  covers a := by
    filter_upwards [eventually_ge_atTop (Encodable.encode a)] with n hn
    exact ⟨⟨_,Nat.lt_succ_of_le hn⟩,by simp⟩

def map (s : Supply α) (f : α → β) (h : Function.Surjective f) : Supply β where
  Idx := s.Idx
  finite := s.finite
  get n i := f (s.get n i)
  covers b := by
    obtain ⟨a,rfl⟩ := h b
    filter_upwards [s.covers a] with n hn
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,congrArg f hi⟩

def vec (s : Supply α) (I : Type) [Fintype I] [DecidableEq I] : Supply (I → α) where
  Idx n := I → s.Idx n
  finite n := by letI := s.finite n; exact inferInstance
  get n i j := s.get n (i j)
  covers a := by
    filter_upwards [eventually_all.mpr (fun j => s.covers (a j))] with n hn
    choose i hi using hn
    exact ⟨i,funext hi⟩

def some (s : Supply α) {P : α → Prop} (f : ∀ x, Seek (P x)) :
    Seek (∃ x, P x) where
  trial n := by
    letI := s.finite n
    exact decide (∃ i, (f (s.get n i)).trial n = true)
  safe n h := by
    let _ := s.finite n
    obtain ⟨i,hi⟩ := of_decide_eq_true h
    exact ⟨_,(f (s.get n i)).safe n hi⟩
  live h := by
    obtain ⟨a,ha⟩ := h
    filter_upwards [s.covers a,(f a).live ha] with n hn t
    obtain ⟨i,hi⟩ := hn
    let _ := s.finite n
    exact decide_eq_true ⟨i,by rw [hi]; exact t⟩

end Supply
end Squares.One.Search
