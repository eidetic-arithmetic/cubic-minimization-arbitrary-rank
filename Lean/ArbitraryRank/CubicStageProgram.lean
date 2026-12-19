import CubicConeProgram
import CubicTestRows

/-! Compile finite lower and upper certificates for escape, and finite geometric stages of the threshold sieve. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {b : A → ℕ}
namespace Program
variable (q : Program A) {x : (p : A) → Space (Fin (q.n p))}

theorem lower (hb : Knows A b) :
    Says D A (fun p => (q.input p).LowerTest (b p)) := by
  refine Says.allV q.spatial (P := fun p x => (q.input p).admissible x →
    LinearStage (b p) x → -(b p:ℝ*) ≤ (q.input p).eval x) ?_
  intro B j x hx _
  refine ((q.pull j).admissible hx).imp (Says.imp ?_
    ((Expr.nat (j.known hb)).neg.le ((q.pull j).eval hx)))
  refine Says.slices (j.known q.hn) (j.known hb) (P := fun p _ s =>
    ∀ ⦃y⦄, StdV y → s.atPoint y = x p → Levels (b (j p)) y) ?_
  intro C r k hk s hs
  refine Says.allV (Shape.fin hk) (P := fun p y =>
    (s p).atPoint y = x (r p) → Levels (b (j (r p))) y) ?_
  intro E t _ hy _
  exact (((hs.pull t).atPoint hy).eq ((hx.pull r).pull t)).imp
    (Vector.levels (hn := t.known hk) hy (t.known (r.known (j.known hb))))

theorem safe (hb : Knows A b) :
    Says D A (fun p => (q.input p).SafeTest (b p)) := by
  refine Says.slices q.hn hb (P := fun p _ s => (q.input p).admissible s.o →
    (s.model (q.input p)).Leading ∧ ∀ v, ZedV v → Box (b p) v →
    (s.model (q.input p)).K v → (s.model (q.input p)).Returns v) ?_
  intro B j _ hk s hs
  refine ((q.pull j).admissible hs.origin).imp (((q.pull j).leading hs).both ?_)
  refine Says.allZ (Shape.fin hk) (j.known hb) ?_
  intro C r _ hv _ _
  exact ((q.pull (j.thenDo r)).cone (hs.pull r) hv).imp
    ((q.pull (j.thenDo r)).returns (hs.pull r) hv)

theorem stage {z : A → ℤ} (hb : Knows A b) (hz : Expr D A (fun p => (z p:ℝ*)))
    (hx : Vector D q.spatial x) :
    Says D A (fun p => (q.input p).Stage (z p) (b p) (x p)) := by
  have hm : Says D A (fun p => ∀ v, ZedV v → Box (b p) v → (q.input p).Move (x p) v) :=
    Says.allZ q.spatial hb fun j _ hv _ _ => (q.pull j).move (hx.pull j) hv
  let P p k (s : Slice (q.n p) k) := ∀ ⦃y⦄, StdV y → s.atPoint y = x p →
    Levels (b p) y ∧ ((q.input p).admissible s.o →
      (s.model (q.input p)).K y → (s.model (q.input p)).Returns y)
  have hs : Says D A (fun p => ∀ ⦃k⦄ (s : Slice (q.n p) k), s.Tested (b p) → P p k s) := by
    refine Says.slices q.hn hb (P := P) ?_
    intro B j _ hk s h
    refine Says.allV (Shape.fin hk) (P := fun p y => (s p).atPoint y = x (j p) →
      Levels (b (j p)) y ∧ ((q.input (j p)).admissible (s p).o →
        ((s p).model (q.input (j p))).K y → ((s p).model (q.input (j p))).Returns y)) ?_
    intro C r _ hy _
    let u := q.pull (j.thenDo r)
    exact (((h.pull r).atPoint hy).eq (hx.pull (j.thenDo r))).imp
      ((Vector.levels (hn := r.known hk) hy (r.known (j.known hb))).both
        ((u.admissible (h.pull r).origin).imp
          ((u.cone (h.pull r) hy).imp (u.returns (h.pull r) hy))))
  refine ((q.admissible hx).both (((q.eval hx).le hz).both (hm.both hs))).congr ?_
  intro p
  exact ⟨fun h => ⟨h.1,h.2.1,fun _ => h.2.2.1 _,h.2.2.2⟩,
    fun h => ⟨h.feasible,h.cost,fun _ => @h.moves _,h.slices⟩⟩

end Program

#print axioms Program.lower
#print axioms Program.safe
#print axioms Program.stage
end CubicMin.Machine
