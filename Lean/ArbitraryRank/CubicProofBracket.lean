import CubicProofLog

/-! Uniform real-order enclosures fit inside a rational bracket with room to spare. One denominator works for the entire matrix. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical
open PowerSystem


variable {ι : Type} [Fintype ι] {M : Op ι} {X : ι → ι → ℝ*} {t : ℕ}

def Displays (X : ι → ι → ℝ*) (M : Op ι) :=
  ∀ i j, exponential (M (unitV j) i) = X i j

def Around (t : ℕ) (X : ι → ι → ℝ*) (Y A : Entries ι ι) :=
  ∀ i, Interval t (X i.1 i.2) (Y i) (A i)

theorem Displays.actual (h : Displays X M) (hm : StdMap M) (ht : 0 < t) :
    ∃ Y, StdV Y ∧ Around t X Y (mat M) := by
  refine ⟨fun i => exponential (mat M i / t),fun i =>
    ((hm.mat i).div (Std.nat _)).exponential,fun i => ?_⟩
  rw [← h]
  exact true_interval ht _

def tight (hm : StdMap M) : Bracket M where
  approx b := (bracket hm).approx (b+b+1)
  rat b := (bracket hm).rat _
  close b i := ((bracket hm).close _ i).trans (by
    unfold margin
    exact inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr (by omega)) _))

theorem half_margin (b : ℕ) : margin (b+b+1) + margin (b+b+1) = margin b := by
  unfold margin
  push_cast
  have h : 0 < (b : ℝ*) + (b : ℝ*) + 1 + 1 := by positivity
  have h' : 0 < (b : ℝ*) + 1 := by positivity
  field_simp
  ring

theorem Displays.fits (h : Displays X M) (hm : StdMap M) (b : ℕ) :
    ∃ t : ℕ, 0 < t ∧ ∀ Y A, Around t X Y A → (tight hm).In b A := by
  let r := margin (b+b+1)
  have hr : 0 < r := margin_pos _
  have hrs : Std r := (margin_rat _).std
  let F (i : ι × ι) := (X i.1 i.2 + (X i.1 i.2)⁻¹)^2 / r
  have hs : StdV F := by
    intro i
    have hx : Std (X i.1 i.2) := by rw [← h];exact (hm.mat i).exponential
    unfold F
    rw [sq]
    exact ((hx.add hx.inv).mul (hx.add hx.inv)).div hrs
  obtain ⟨a,ha⟩ := hs.box.exists
  let t := a+1
  have ht : 0 < t := Nat.succ_pos _
  obtain ⟨W,-,hw⟩ := h.actual hm ht
  refine ⟨t,ht,fun Y A hy i => ?_⟩
  have hu := hy i
  have hv := hw i
  have he : W i = Y i := (pow_left_inj₀ hv.1.le hu.1.le ht.ne').mp
    (hv.2.1.trans hu.2.1.symm)
  rw [he] at hv
  have hb : (X i.1 i.2 + (X i.1 i.2)⁻¹)^2 ≤ r*t := by
    rw [mul_comm,← div_le_iff₀ hr]
    exact (le_abs_self (F i)).trans ((ha i).trans (Nat.cast_le.mpr (Nat.le_succ a)))
  have hc := hu.close hv.2.2 ht hb
  refine (abs_sub_le (A i) (mat M i) _).trans ?_
  exact (add_le_add hc ((bracket hm).close (b+b+1) i)).trans_eq (half_margin b)

#print axioms Displays.actual
#print axioms half_margin
#print axioms Displays.fits
end CubicMin.Machine.Powers
