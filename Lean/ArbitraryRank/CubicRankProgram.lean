import CubicOrbitCodes

/-! Check the algebraic rank witness, integral operators and positive algebraic bases in variable dimension. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

theorem Expr.integerPower {x : A → ℝ*} {z : A → ℕ} (h : Expr D A x) (hz : Knows A z) :
    Expr D A (fun p => x p ^ integer (z p)) := by
  have ha := h.pow (hz.first.sub hz.second)
  have hb := h.pow (hz.second.sub hz.first)
  refine ((Says.read (D := D) (A := A) (hz.second.testLe hz.first)).ite ha hb.inv).congr ?_
  intro p
  unfold integer
  split
  · rename_i he
    have := of_decide_eq_true he
    rw [← Int.ofNat_sub this,zpow_natCast]
  rename_i he
  have hh := le_of_not_ge (of_decide_eq_false (show decide _ = false from Bool.eq_false_iff.mpr he))
  rw [← neg_sub,← Int.ofNat_sub hh,zpow_neg,zpow_natCast]

namespace Powers
variable {m r w z L : A → ℕ} {i k : (p : A) → Fin (m p)}

theorem arrayExpr {t : ∀ p, Fin (r p)} (hw : Knows A w) (hi : Idx i) (ht : Idx t) :
    Expr D A (fun p => array D (m p) (r p) (w p) (i p) (t p)) :=
  Expr.lit ((hw.field hi).field ht)

theorem targetExpr (hm : Knows A m) (hL : Knows A L) (hi : Idx i) (hk : Idx k) :
    Expr D A (fun p => target (L p) (i p) (k p)) := by
  have hi' : (Shape.fin hm).Slot i := hi
  have hk' : (Shape.fin hm).Slot k := hk
  exact (hk'.same hi').ite ((Expr.nat hL).pow hm.succ) Expr.one

theorem extentExpr (hm : Knows A m) (hw : Knows A w) :
    Expr D A (fun p => extent (array D (m p) (m p) (w p))) := by
  unfold extent
  refine Expr.prod hm ?_
  intro B j i hi
  refine Expr.prod (j.known hm) ?_
  intro C u k hk
  have he := arrayExpr (D := D) (t := k) (i := fun p => i (u p)) (u.known (j.known hw))
    (u.known hi) hk
  exact (he.lt Expr.one).ite he.inv he

theorem powerExpr (hm : Knows A m) (hw : Knows A w) (hz : Knows A z) (hi : Idx i) (hk : Idx k) :
    Expr D A (fun p => power (array D (m p) (m p) (w p))
      (powers (m p) (z p) (i p)) (k p)) := by
  unfold power
  refine Expr.prod hm ?_
  intro B j l hl
  exact (arrayExpr (t := l) (i := fun p => k (j p)) (j.known hw) (j.known hk) hl).integerPower
    (((j.known hz).field (j.known hi)).field hl)

theorem rankFormula (hm : Knows A m) (hw : Knows A w) (hL : Knows A L) (hz : Knows A z) :
    Says D A (fun p => Rank (array D (m p) (m p) (w p)) (L p) (powers (m p) (z p))) := by
  unfold Rank
  refine (Expr.one.lt (Expr.nat hL)).both (((extentExpr hm hw).le (Expr.nat hL)).both ?_)
  refine Says.each hm ?_
  intro B j i hi
  refine Says.each (j.known hm) ?_
  intro C u k hk
  let e := j.thenDo u
  have h := powerExpr (i := fun p => i (u p)) (k := k) (D := D) (e.known hm)
    (e.known hw) (e.known hz) (u.known hi) hk
  have g := targetExpr (i := fun p => i (u p)) (k := k) (D := D)
    (e.known hm) (e.known hL) (u.known hi) hk
  have hc := Expr.nat (D := D) (e.known hL)
  exact (h.le (g.mul hc)).both (g.le (h.mul hc))

end Powers

#print axioms Expr.integerPower
#print axioms Powers.rankFormula
end CubicMin.Machine
