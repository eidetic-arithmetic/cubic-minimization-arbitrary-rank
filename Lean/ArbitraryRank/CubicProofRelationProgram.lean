import CubicProofRelation
import CubicProofSpaceProgram

/-! Compile the relative relation test, including the extra equation for the prescribed value. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {m v c : A → ℕ} {hm : Knows A m}
  {L : (p : A) → Space (Fin (m p))} {a : A → ℝ*}

theorem certProgram (hv : Knows A v) (hL : Vector D (Shape.fin hm) L)
    (ha : Expr D A a) (hc : Knows A c) :
    Says D A (fun p => Cert (v p) (L p) (a p) (c p)) := by
  have hn : Knows A (fun p => Fintype.card (Option (Fin (m p)))) := by
    simp only [Fintype.card_option,Fintype.card_fin]
    exact hm.succ
  have hr : Knows A (fun p => Fintype.card (Option (Fin (count (v p))))) := by
    simp only [Fintype.card_option,Fintype.card_fin]
    exact (countKnown hv).succ
  unfold Cert
  refine Relation.testProgram hc hn hr ?_
  intro B j n d u hn hd hu
  simp only [Option.forall]
  refine Says.both (Says.both (Relation.equationProgram hn hd hu (ha.pull j).inv) ?_) ?_
  · refine Says.each (j.known hm) ?_
    intro C k i hi
    exact Relation.equationProgram (k.known hn) (k.known hd) (k.known hu) ((hL.pull j) k i hi)
  refine Says.each (j.known (countKnown hv)) ?_
  intro C k i hi
  refine Says.both (Relation.equationProgram (k.known hn) (k.known hd) (k.known hu) Expr.one) ?_
  have ht := rowKnown (k.known (j.known hv)) (i := i) hi
  refine Says.each (k.known (j.known hm)) ?_
  intro E l r hri
  have hp := (Expr.nat (D := D) (A := E) (Reads.const 2)).integerPower ((l.known ht).field hri)
  refine Relation.equationProgram (l.known (k.known hn)) (l.known (k.known hd))
    (l.known (k.known hu)) (hp.congr ?_)
  intro p
  simp only [Nat.cast_ofNat]
  rfl

#print axioms certProgram
end CubicMin.Machine.Powers
