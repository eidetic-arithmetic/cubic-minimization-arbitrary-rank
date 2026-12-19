import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Real scales in the compactness argument. All standard parts are taken only
after proving finiteness. We use mathlib's ultrapower of the reals. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

open ArchimedeanClass Hyperreal

def Lim (x : ℝ*) : Prop := 0 ≤ mk x

def sh (x : ℝ*) : ℝ* := ↑(stdPart x)

def Std (x : ℝ*) : Prop := sh x = x

structure Near (x a : ℝ*) : Prop where
  lim : Lim x
  part : sh x = a

abbrev Tiny (x : ℝ*) : Prop := Near x 0

def Huge (x : ℝ*) : Prop := ∀ ⦃y : ℝ*⦄, Lim y → y < x

variable {x y z a b : ℝ*}

theorem Lim.zero : Lim 0 := by simp [Lim]
theorem Lim.one : Lim 1 := by simp [Lim]
theorem Lim.real (r : ℝ) : Lim ↑r := archimedeanClassMk_coe_nonneg r
theorem Lim.add (hx : Lim x) (hy : Lim y) : Lim (x + y) :=
  (le_min hx hy).trans (min_le_mk_add x y)
theorem Lim.sub (hx : Lim x) (hy : Lim y) : Lim (x - y) :=
  (le_min hx hy).trans (min_le_mk_sub x y)
theorem Lim.neg (hx : Lim x) : Lim (-x) := by simpa [Lim] using hx
theorem Lim.abs (hx : Lim x) : Lim |x| := by simpa [Lim] using hx
theorem Lim.mul (hx : Lim x) (hy : Lim y) : Lim (x * y) := by
  rw [Lim, mk_mul]
  exact add_nonneg hx hy
theorem Lim.pow (hx : Lim x) (n : ℕ) : Lim (x ^ n) := by
  induction n with
  | zero => simpa using Lim.one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem Lim.of_abs_le (hy : Lim y) (h : |x| ≤ y) : Lim x :=
  le_trans hy (mk_le_mk_of_abs (h.trans (le_abs_self _)))
theorem Lim.of_le (hy : Lim y) (h : 0 ≤ x) (hle : x ≤ y) : Lim x :=
  hy.of_abs_le (by rwa [abs_of_nonneg h])

theorem Lim.near (hx : Lim x) : Near x (sh x) := ⟨hx, rfl⟩
theorem Std.real (r : ℝ) : Std ↑r := by simp [Std, sh]
theorem std_sh (x : ℝ*) : Std (sh x) := Std.real _
theorem Std.lim (hx : Std x) : Lim x := hx ▸ Lim.real (stdPart x)
theorem Std.near (hx : Std x) : Near x x := ⟨hx.lim, hx⟩
theorem Std.zero : Std 0 := by simp [Std, sh]
theorem Std.one : Std 1 := by simp [Std, sh]
theorem Std.nat (n : ℕ) : Std n := by
  simpa using (map_natCast coeRingHom n ▸ (Std.real (n : ℝ)) : Std (n : ℝ*))
theorem Std.int (n : ℤ) : Std n := by
  simpa using (map_intCast coeRingHom n ▸ (Std.real (n : ℝ)) : Std (n : ℝ*))
theorem Std.ofNat (n : ℕ) [n.AtLeastTwo] : Std (ofNat(n)) := Std.nat n
theorem Near.std (hx : Near x a) : Std a := hx.part ▸ std_sh x
theorem Near.eq (hx : Near x a) (hy : Near x b) : a = b := hx.part.symm.trans hy.part
theorem Near.add (hx : Near x a) (hy : Near y b) : Near (x + y) (a + b) := by
  refine ⟨hx.lim.add hy.lim, ?_⟩
  rw [← hx.part, ← hy.part, sh, sh, sh, stdPart_add hx.lim hy.lim, coe_add]
theorem Near.sub (hx : Near x a) (hy : Near y b) : Near (x - y) (a - b) := by
  refine ⟨hx.lim.sub hy.lim, ?_⟩
  rw [← hx.part, ← hy.part, sh, sh, sh, stdPart_sub hx.lim hy.lim, coe_sub]
theorem Near.mul (hx : Near x a) (hy : Near y b) : Near (x * y) (a * b) := by
  refine ⟨hx.lim.mul hy.lim, ?_⟩
  rw [← hx.part, ← hy.part, sh, sh, sh, stdPart_mul hx.lim hy.lim, coe_mul]
theorem Near.neg (hx : Near x a) : Near (-x) (-a) := by
  simpa using Std.zero.near.sub hx
theorem Near.pow (hx : Near x a) (n : ℕ) : Near (x ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using Std.one.near
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hx
theorem Near.le (hx : Near x a) (hy : Near y b) (h : x ≤ y) : a ≤ b := by
  rw [← hx.part, ← hy.part, sh, sh, coe_le_coe]
  exact stdPart_monotoneOn hx.lim hy.lim h
theorem Near.nonneg (hx : Near x a) (h : 0 ≤ x) : 0 ≤ a := Std.zero.near.le hx h
theorem Near.nonpos (hx : Near x a) (h : x ≤ 0) : a ≤ 0 := hx.le Std.zero.near h
theorem Near.lt (hx : Near x a) (hy : Near y b) (h : a < b) : x < y :=
  lt_of_not_ge fun hn => h.not_ge (hy.le hx hn)
theorem Near.pos (hx : Near x a) (h : 0 < a) : 0 < x := Std.zero.near.lt hx h
theorem Near.tiny (hx : Near x a) : Tiny (x - a) := by simpa using hx.sub hx.std.near

theorem Std.add (hx : Std x) (hy : Std y) : Std (x + y) := (hx.near.add hy.near).part
theorem Std.sub (hx : Std x) (hy : Std y) : Std (x - y) := (hx.near.sub hy.near).part
theorem Std.neg (hx : Std x) : Std (-x) := hx.near.neg.part
theorem Std.mul (hx : Std x) (hy : Std y) : Std (x * y) := (hx.near.mul hy.near).part
theorem Std.inv (hx : Std x) : Std x⁻¹ := by
  rw [Std, sh, stdPart_inv, coe_inv]
  exact congrArg Inv.inv hx
theorem Std.div (hx : Std x) (hy : Std y) : Std (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv
theorem Std.abs (hx : Std x) : Std |x| := by
  rcases le_total 0 x with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact hx.neg

theorem Huge.pos (hx : Huge x) : 0 < x := hx Lim.zero
theorem Huge.not_lim (hx : Huge x) : ¬Lim x := fun h => (hx h).false
theorem huge_of_nonneg (hx : 0 ≤ x) (h : ¬Lim x) : Huge x := by
  intro y hy
  exact lt_of_not_ge fun he => h (hy.of_le hx he)
theorem Huge.mono (hx : Huge x) (h : x ≤ y) : Huge y := fun _ hy => (hx hy).trans_le h
theorem Huge.sub (hx : Huge x) (hy : Lim y) : Huge (x - y) :=
  fun _ hz => lt_sub_iff_add_lt.mpr (hx (hz.add hy))
theorem Huge.add (hx : Huge x) (hy : Lim y) : Huge (x + y) := by
  simpa using hx.sub hy.neg
theorem Huge.inv (hx : Huge x) : Tiny x⁻¹ := by
  have hl : Lim x⁻¹ := Lim.one.of_le (inv_nonneg.mpr hx.pos.le)
    (inv_le_one_of_one_le₀ (hx Lim.one).le)
  exact ⟨hl, by
    rw [sh, stdPart_inv, stdPart_eq_zero.mpr (lt_of_not_ge hx.not_lim).ne, inv_zero, coe_zero]⟩
theorem Huge.of_inv (hp : 0 < x) (h : Tiny x⁻¹) : Huge x := by
  refine huge_of_nonneg hp.le fun hl => ?_
  have ha := h.mul hl.near
  rw [inv_mul_cancel₀ hp.ne', zero_mul] at ha
  exact one_ne_zero (Std.one.near.eq ha)
theorem Near.zero_mul (hx : Tiny x) (hy : Lim y) : Tiny (x * y) := by
  simpa using hx.mul hy.near
theorem Near.mul_zero (hx : Lim x) (hy : Tiny y) : Tiny (x * y) := by
  simpa using hx.near.mul hy
theorem Huge.div (hy : Huge y) (hx : Lim x) : Tiny (x / y) := by
  rw [div_eq_mul_inv]; exact Near.mul_zero hx hy.inv
theorem Huge.cancel (hy : Huge y) (h : Lim (y * x)) : Tiny x := by
  have hh := hy.inv.zero_mul h
  rwa [inv_mul_cancel_left₀ hy.pos.ne'] at hh
theorem Huge.mul (hx : Huge x) (hy : Huge y) : Huge (x * y) :=
  hx.mono (le_mul_of_one_le_right hx.pos.le (hy Lim.one).le)
theorem Huge.ratio (hx : Huge (x / y)) (hy : 0 < y) (hz : Lim z) : z * y < x :=
  (lt_div_iff₀ hy).mp (hx hz)

theorem Lim.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ*}
    (hf : ∀ i ∈ s, Lim (f i)) : Lim (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lim.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add (ih fun j h => hf j (Finset.mem_insert_of_mem h))

theorem Near.sum {ι : Type*} {s : Finset ι} {f g : ι → ℝ*}
    (hf : ∀ i ∈ s, Near (f i) (g i)) : Near (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Std.zero.near
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add (ih fun j h => hf j (Finset.mem_insert_of_mem h))

theorem Std.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ*}
    (hf : ∀ i ∈ s, Std (f i)) : Std (∑ i ∈ s, f i) :=
  (Near.sum fun i h => (hf i h).near).part

#print axioms Huge.cancel
end CubicMin
