import CubicExplicitExceptions

/-! Compile distinctness, nonvanishing and coverage. The searched code can represent the empty list. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine
variable {A : Context} {n b k : A → ℕ}


theorem normal_program (D : Dialect) (hk : Knows A k) (hb : Knows A b) :
    Machine.Vector D (Shape.time hk) (fun p => Pivot.entries (Frames.normal (k p) (b p))) := by
  intro B j i hi
  exact Frames.exception (hk := j.known hk) (j.known hb) (Machine.Vector.unit (i := i) hi)

theorem covers_program (D : Dialect) (hk : Knows A k) (hn : Knows A n) (hb : Knows A b) :
    Says D A (fun p => Covers (k p) (n p) (fieldList (b p))) := by
  simp only [Covers,rows_ofFn,List.nodup_ofFn,Function.Injective,List.mem_ofFn]
  have hl := hb.fields
  refine Says.both (Says.each hl.length ?_) (Says.both (Says.no (Says.any hl.length ?_))
    (Says.allZ (Shape.time hk) hn ?_))
  · intro B j i hi
    refine Says.each (j.known hl.length) ?_
    intro C t g hg
    let w := j.thenDo t
    have hi' := normal_program D (j.known hk) (Reads.get (i := i) (j.known hl) hi)
    have hg' := normal_program D (w.known hk) (Reads.get (i := g) (w.known hl) hg)
    exact ((hi'.pull t).eq hg').imp (Shape.Slot.same (s := Shape.fin (w.known hl.length))
      (i := fun p => i (t p)) (k := g) (t.known hi) hg)
  · intro B j i hi
    exact (normal_program D (j.known hk) (Reads.get (i := i) (j.known hl) hi)).eq
      Machine.Vector.zero
  intro B j x hx _ _
  refine (hx.eq Machine.Vector.zero).no.imp (Says.any (j.known hl.length) ?_)
  intro C t g hg
  let w := j.thenDo t
  exact (normal_program D (w.known hk) (Reads.get (i := g) (w.known hl) hg)).eq (hx.pull t)

theorem cover_table (D : Dialect) :
    ∃ g : ℕ × ℕ → ℕ, Computable g ∧ ∀ p, Covers p.1 p.2 (fieldList (g p)) := by
  refine find_table (R := D) (P := fun p : ℕ × ℕ => fun z => Covers p.1 p.2 (fieldList z))
    ?_ (fun p => cover_exists _ _)
  have h := know_id ((ℕ × ℕ) × ℕ)
  exact covers_program D h.fst.fst h.fst.snd h.snd

#print axioms cover_table
end CubicMin.Explicit
