import CubicProofRoute
import CubicProofClean
import CubicProofDirections
import CubicProofUnits
import CubicProofStable

/-! One finite certificate rule for ruling out a clean power-sign system on its exponent subspace. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {D : Dialect} {P Q : Book} {m v u s a r b t c z : ℕ} {M : Op (Fin m)}

def Cases (D : Dialect) (M : Op (Fin m)) (P : Book) (v c : ℕ)
    (S : PowerSystem (Fin m)) (R : PowerRow (Fin m)) (z : ℕ) :=
  ∀ i k : R.I, i ≠ k → ∀ e : Fin (count z), 0 < values D z e →
    Drop D M P v c S (R.l i - R.l k) (values D z e)

def EmptyBox (M : Op (Fin m)) (v c : ℕ) (S : PowerSystem (Fin m)) :=
  ∀ x, ZedV x → Box c x → x ∈ plane m v → ¬S.Pass (M x)

namespace EffectiveUnits
variable (U : EffectiveUnits D)

def RowOK (M : Op (Fin m)) (a : ℕ) (P : Book) (v s b c r : ℕ) :=
  U.limit m a r b ≤ c ∧
  Cases D M P v c (readSystem D m s) (readRow D m r) (U.ratios m a r b)

def RowsOK (M : Op (Fin m)) (a : ℕ) (P : Book) (v s b c : ℕ) :=
  ∀ j, U.RowOK M a P v s b c (rowAt s j)

def Step (M : Op (Fin m)) (a : ℕ) (P : Book) (v u s b t c : ℕ) :=
  Valid M v u c ∧
  Neat (plane m v) (plane m u) (readSystem D m s) ∧
  b ≤ c ∧
  Directions (array D m m a) (plane m v) (plane m u) (readSystem D m s) b t ∧
  EmptyBox M v c (readSystem D m s) ∧
  U.RowsOK M a P v s b c ∧
  Tops D P v u b (readSystem D m s)

def rule (M : Op (Fin m)) (a : ℕ) : Rule := fun P r =>
  U.Step M a P (slot r 0) (slot r 1) (slot r 2) (slot r 3) (slot r 4) (slot r 5)

theorem grows (M : Op (Fin m)) (a : ℕ) : Grows (U.rule M a) := by
  intro P Q h r hr
  obtain ⟨hv,hc,hb,hd,he,hs,ht⟩ := hr
  exact ⟨hv,hc,hb,hd,he,fun j => ⟨(hs j).1,fun i k hik e hp =>
    ((hs j).2 i k hik e hp).mono h⟩,ht.mono h⟩

end EffectiveUnits

#print axioms EffectiveUnits.grows
end CubicMin.Machine.Powers
