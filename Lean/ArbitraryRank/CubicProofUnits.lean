import CubicProofCodes
import CubicProofInput
import CubicUnitBounds

/-! The quantitative arithmetic input is only a uniform lower estimate and a finite list of exceptional ratios for one exponential sum. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



def values (D : Dialect) (v : ℕ) (i : Fin (count v)) := D.coeff (atRow v i)

def termRatio {ι : Type} [Fintype ι] (R : PowerRow ι) (i k : R.I) (z : Space ι) :=
  exponential ((R.l i - R.l k) z)

structure Estimate (D : Dialect) {m : ℕ} (M : Op (Fin m))
    (R : PowerRow (Fin m)) (b c v : ℕ) : Prop where
  lower : ∀ x, ZedV x → ¬Box c x → R.Regular (M x) →
    R.Lower (M x) (PowerSystem.margin b * gauge x)
  ratios : ∀ x, ZedV x → ¬R.Regular (M x) →
    ∃ i k : R.I, i ≠ k ∧ ∃ t, termRatio R i k (M x) = values D v t

/-- A uniform, single-row version of the two estimates in UnitBounds.
The table takes dimension, positive algebraic bases, a single row and a
requested error parameter. No sign decision, independence test, or lattice
computation occurs in the two specifications. -/
structure EffectiveUnits (D : Dialect) where
  table : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ
  computes : Computable table
  spec : ∀ m a r b (M : Op (Fin m)), Displays (array D m m a) M →
    (∀ i, (readRow D m r).a i ≠ 0) →
    Estimate D M (readRow D m r) b (table (m,a,r,b)).1 (table (m,a,r,b)).2

namespace EffectiveUnits
variable {A : Context} {D : Dialect} (U : EffectiveUnits D)

def limit (U : EffectiveUnits D) (m a r b : ℕ) := (U.table (m,a,r,b)).1
def ratios (U : EffectiveUnits D) (m a r b : ℕ) := (U.table (m,a,r,b)).2

theorem read (q : Data D A) {r b : A → ℕ} (hr : Knows A r) (hb : Knows A b) :
    Knows A (fun p => U.table (q.m p,q.a p,r p,b p)) :=
  (q.hm.pair (q.ha.pair (hr.pair hb))).map U.computes

end EffectiveUnits

#print axioms EffectiveUnits.read
end CubicMin.Machine.Powers
