import CubicRealPower
import CubicPowerGap

/-! The two arithmetic inputs for simultaneous signs. Ratios are
specified by real logarithms of positive algebraic numbers. The
lower estimate is for nonvanishing subsums, with no separation or
independence requirement on the exponent vectors. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

structure UnitBounds : Prop where
  ratios : ∀ {ι : Type} [Fintype ι] {M : Op ι}, LogEntries M →
    ∀ r : PowerRow ι, (∀ i, r.a i ≠ 0) →
    ∃ E : Finset ℝ*, (∀ a ∈ E, IsRealLog a) ∧ ∀ x, ZedV x → ¬r.Regular (M x) →
      ∃ i j, i ≠ j ∧ (r.l i - r.l j) (M x) ∈ E
  lower : ∀ {ι : Type} [Fintype ι] {M : Op ι}, LogEntries M →
    ∀ r : PowerRow ι, (∀ i, r.a i ≠ 0) → ∀ b : ℕ, ∃ c : ℕ, ∀ x, ZedV x → ¬Box c x →
      r.Regular (M x) → r.Lower (M x) (PowerSystem.margin b * gauge x)

namespace PowerSystem
variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}
  {s : PowerSystem ι} {x : Space ι}

structure Bounds (d : SignDomain M) (s : PowerSystem ι) where
  b : ℕ
  c : ℕ
  E : s.J → Finset ℝ*
  limit : b ≤ c
  covers : ∀ x ∈ d.V, ZedV x → Minimal d x → ¬Box b x →
    ∃ v, ZedV v ∧ Box b v ∧ d.Direction v ∧ s.Gap v (M x) (margin b * gauge x)
  logs : ∀ j, ∀ a ∈ E j, IsRealLog a
  ratios : ∀ j x, ZedV x → ¬(s.row j).Regular (M x) →
    ∃ i k, i ≠ k ∧ ((s.row j).l i - (s.row j).l k) (M x) ∈ E j
  lower : ∀ x, ZedV x → ¬Box c x → s.Regular (M x) →
    ∀ j, (s.row j).Lower (M x) (margin b * gauge x)

omit [Fintype ι] in
theorem inside {b c : ℕ} (h : b ≤ c) (hx : Box b x) : Box c x :=
  fun i => (hx i).trans (Nat.cast_le.mpr h)

def bounds [DecidableEq ι] (R : RCF.Decision) (U : UnitBounds)
    (h : LogEnvelope M) (hl : LogEntries M) (hc : s.Clean d) : Bounds d s := by
  let b := R.coverNumber d s h hl
  let L := fun j => U.lower hl (s.row j) (hc.coeff j) b.val
  let A := fun j => U.ratios hl (s.row j) (hc.coeff j)
  let c := max b.val (Finset.univ.sup (fun j => (L j).choose))
  refine ⟨b.val,c,fun j => (A j).choose,le_max_left _ _,?_,
    fun j => (A j).choose_spec.1,fun j => (A j).choose_spec.2,?_⟩
  · intro x hx hz hm ho
    exact b.property.use hl.std hz.std hx hm ho
  · intro x hz ho hr j
    have hh : (L j).choose ≤ c := (Finset.le_sup (f := fun i => (L i).choose)
      (Finset.mem_univ j)).trans (le_max_right _ _)
    exact (L j).choose_spec x hz (fun hh' => ho (inside hh hh')) (hr j)

#print axioms bounds
end PowerSystem
end CubicMin
