import CubicMonomialTable
import Mathlib.NumberTheory.NumberField.Basic

/-! A subspace estimate for separated unit sequences suffices
for arbitrary regular subsums. We lose half the prescribed exponent
to absorb the finitely many constant factors. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.UnitEstimate
open Filter Finset

def TableRatios : Prop :=
  ∀ {K ι J : Type} [Field K] [NumberField K] [Fintype ι] [Fintype J] (t : Table K ι J),
    ∃ E : Finset Kˣ, ∀ z, ¬Regular (t.val z) →
      ∃ i j, i ≠ j ∧ t.val z i / t.val z j ∈ E

def TableGap : Prop :=
  ∀ {K ι J : Type} [Field K] [NumberField K] [Fintype ι] [Fintype J]
    (t : Table K ι J) (f : K →+* ℝ) (z : ℕ → J → ℤ) (i : ι),
    Separate (fun j n => t.val (z n) j) → ∀ d : ℝ, 0 < d →
      ∀ᶠ n in along, |f (t.vec (z n) i)| ≤
        Real.exp (d * size (z n)) * |f (∑ j, t.vec (z n) j)|

variable {K ι J : Type} [Field K] [NumberField K] [Fintype ι] [Fintype J]
  {t : Table K ι J} {z : ℕ → J → ℤ}

theorem grouped (H : TableGap) (f : K →+* ℝ) (i : ι)
    (hz : ∀ B : ℝ, ∀ᶠ n in along, B ≤ size (z n))
    (hr : ∀ᶠ n in along, Regular (t.val (z n))) {d : ℝ} (hd : 0 < d)
    (D : ℝ) : ∀ᶠ n in along, D * |f (t.vec (z n) i)| ≤
      Real.exp (d * size (z n)) * |f (∑ j, t.vec (z n) j)| := by
  obtain ⟨κ,_,p,w,b,a,hs,he⟩ := clusters (v := fun j n => t.val (z n) j) hr
  let u := t.gather w b
  have hu : Separate (fun j n => u.val (z n) j) := by
    simp only [u,Table.gather_val]
    exact hs
  have hd' := half_pos hd
  let L := D * |f (a i)|
  filter_upwards [H u f z (p i) hu _ hd',hz (L / (d/2)),he] with n hn hB he'
  let A := Real.exp (d/2 * size (z n))
  have hA : L ≤ A := by
    rw [div_le_iff₀ hd',mul_comm] at hB
    exact (hB.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
  have hu' : t.vec (z n) i = (a i : K) * u.vec (z n) (p i) := by
    unfold Table.vec u
    rw [he'.2,Table.gather_val,Units.val_mul]
  have hv : (∑ j, t.vec (z n) j) = ∑ j, u.vec (z n) j := by
    simp only [Table.vec,u,Table.gather_val]
    exact he'.1
  rw [hu',map_mul,abs_mul,← mul_assoc,hv,
    show Real.exp (d*size (z n)) = A*A by
      unfold A;rw [← Real.exp_add];congr 1;ring,
    mul_assoc A]
  exact (mul_le_mul_of_nonneg_right hA (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)

omit [Fintype ι] [NumberField K] in
theorem restrict_regular {v : ι → Kˣ} (h : Regular v) (s : Finset ι) :
    Regular (fun j : s => v j) := by
  classical
  intro I hi
  have hh := h (I.image Subtype.val) (hi.image _)
  rw [Finset.sum_image (g := (Subtype.val : s → ι)) Subtype.val_injective.injOn] at hh
  exact hh

omit [Fintype ι] in
theorem subsum (H : TableGap) (f : K →+* ℝ) {s : Finset ι} {i} (hi : i ∈ s)
    (hz : ∀ B : ℝ, ∀ᶠ n in along, B ≤ size (z n))
    (hr : ∀ᶠ n in along, Regular (t.val (z n))) {d : ℝ} (hd : 0 < d)
    (D : ℝ) : ∀ᶠ n in along, D * |f (t.vec (z n) i)| ≤
      Real.exp (d * size (z n)) * |f (∑ j ∈ s, t.vec (z n) j)| := by
  let u : Table K s J := ⟨fun j => t.a j,fun k j => t.b k j⟩
  have he : ∀ᶠ n in along, Regular (u.val (z n)) := hr.mono fun _ h => restrict_regular h s
  filter_upwards [grouped H f (⟨i,hi⟩ : s) hz he hd D] with n hn
  rw [← Finset.sum_coe_sort s (t.vec (z n))]
  exact hn

#print axioms subsum
end CubicMin.UnitEstimate
