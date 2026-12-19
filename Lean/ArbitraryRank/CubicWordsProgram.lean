import CubicMapProgram
import CubicOrbitSpan

/-! Compute finite orbits through every bounded word in an input set of generators. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {ι : A → Type} [∀ p, Fintype (ι p)] {s : Shape A ι} {b : A → ℕ}
  {x : (p : A) → Space (ι p)} {g : (p : A) → Finset (Op (ι p))}

def Letters (D : Dialect) (s : Shape A ι) (g : (p : A) → Finset (Op (ι p))) :=
  Catalog A (operator D s) (fun p a => a ∈ g p)

theorem Letters.pull (h : Letters D s g) (j : Pull D B A)
    (hj : ∀ p, A.env (j p) = B.env p) :
    Letters D (s.atP j) (fun p => g (j p)) := by
  have h' := Catalog.pull h j
  rw [operator_pull s j hj] at h'
  exact h'

theorem Letters.union {g' : (p : A) → Finset (Op (ι p))} (h : Letters D s g)
    (h' : Letters D s g') : Letters D s (fun p => g p ∪ g' p) :=
  (Catalog.union h h').congr fun _ _ => Finset.mem_union.symm

theorem Letters.image {κ : A → Type} [∀ p, Fintype (κ p)] (t : Shape A κ)
    {u : (p : A) → κ p → Op (ι p)}
    (h : ∀ {B : Context} (j : Pull D B A) (i : (p : B) → κ (j p)),
      (t.atP j).Slot i → Maps D (s.atP j) (s.atP j) (fun p => u (j p) (i p))) :
    Letters D s (fun p => Finset.univ.image (u p)) := by
  refine (Catalog.over D t (decode := operator D s) (R := fun p i a => a = u p i) ?_).congr ?_
  · intro B j hj i hi
    rw [operator_pull s j hj]
    exact (h j i hi).singleton
  intro p x
  simp [eq_comm]

theorem Letters.wordList (h : Letters D s g) (hb : Knows A b) :
    Letters D s (fun p => words (g p) (b p)) := by
  refine Catalog.iterate D (R := fun p m a => a ∈ words (g p) m) hb ?_ ?_
  · exact (Maps.identity (s := s) (D := D)).singleton.congr fun _ _ =>
      Finset.mem_singleton.symm
  intro B j hj m _ h'
  rw [operator_pull s j hj] at h' ⊢
  let t := s.atP j
  have ht : Catalog B (operator D t) (fun p a =>
      ∃ v ∈ g (j p), ∃ w ∈ words (g (j p)) (m p), v.comp w = a) := by
    refine Catalog.bind (h.pull j hj) D (R := fun p v a =>
      ∃ w ∈ words (g (j p)) (m p), v.comp w = a) ?_
    intro C r hr i hi _
    refine (h'.pull r).bind D (R := fun p w a =>
      (operator D t (r p) (i p)).comp w = a) ?_
    intro E l hl _ hk _
    rw [show (fun p => operator D t (r (l p))) = operator D (t.atP (r.thenDo l))
      from operator_pull t (r.thenDo l) (fun p => (hr _).trans (hl p))]
    have hv := (Maps.fromCode t r hi).pull l
    have hw := Maps.fromCode t (r.thenDo l) hk
    exact (hv.comp hw).singleton.congr fun _ _ => eq_comm
  exact (h'.union ht).congr fun _ _ => words_succ.symm

theorem Letters.someWord {Q : (p : A) → Op (ι p) → Prop} (h : Letters D s g) (hb : Knows A b)
    (body : ∀ {B : Context} (j : Pull D B A) (u : (p : B) → Op (ι (j p))),
      Maps D (s.atP j) (s.atP j) u → Says D B (fun p => Q (j p) (u p))) :
    Says D A (fun p => ∃ a ∈ words (g p) (b p), Q p a) :=
  Catalog.any (h.wordList hb) fun j _ hi _ => body j _ (Maps.fromCode s j hi)

#print axioms Letters.wordList
#print axioms Letters.someWord
end CubicMin.Machine
