import CubicStandard

/-! Two size classes at an infinite height. Slow means bounded by every
positive power of T. Its maximal ideal consists of the quantities that
decay at least as fast as one fixed positive inverse power. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

def Slow (T x : ℝ*) : Prop := ∀ n : ℕ, |x| ^ n ≤ T
def Small (T x : ℝ*) : Prop := ∀ ⦃s⦄, Slow T s → Tiny (s*x)

variable {T x y z : ℝ*}

theorem Slow.huge_or_one (hx : Slow T x) : 1 ≤ T := by simpa using hx 0
theorem Slow.of_abs_le (hy : Slow T y) (h : |x| ≤ |y|) : Slow T x :=
  fun n => (pow_le_pow_left₀ (abs_nonneg _) h n).trans (hy n)
theorem Slow.of_le (hy : Slow T y) (h : 0 ≤ x) (h' : x ≤ y) : Slow T x :=
  hy.of_abs_le (by rw [abs_of_nonneg h];exact h'.trans (le_abs_self _))
theorem Slow.abs (hx : Slow T x) : Slow T |x| := fun n => by rw [abs_abs];exact hx n
theorem Slow.neg (hx : Slow T x) : Slow T (-x) := fun n => by rw [abs_neg];exact hx n
theorem Huge.slow (hT : Huge T) (hx : Lim x) : Slow T x := fun n => (hT (hx.abs.pow n)).le
theorem Slow.max (hx : Slow T x) (hy : Slow T y) : Slow T (max x y) := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
theorem Slow.sq (hx : Slow T x) : Slow T (x^2) := fun n => by
  rw [abs_pow,← pow_mul]
  exact hx _
theorem Slow.mul (hx : Slow T x) (hy : Slow T y) : Slow T (x*y) := by
  apply (hx.abs.max hy.abs).sq.of_abs_le
  rw [abs_mul,abs_of_nonneg (sq_nonneg (Max.max |x| |y|)),pow_two]
  exact mul_le_mul (le_max_left ..) (le_max_right ..) (abs_nonneg _)
    ((abs_nonneg _).trans (le_max_left ..))
theorem Slow.add (hT : Huge T) (hx : Slow T x) (hy : Slow T y) : Slow T (x+y) := by
  apply ((hT.slow (Std.ofNat 2).lim).mul (hx.abs.max hy.abs)).of_abs_le
  apply le_trans (abs_add_le ..)
  apply le_trans _ (le_abs_self _)
  rw [two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)
theorem Slow.sub (hT : Huge T) (hx : Slow T x) (hy : Slow T y) : Slow T (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hT hy.neg
theorem Slow.pow (hT : Huge T) (hx : Slow T x) (n : ℕ) : Slow T (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact hT.slow Lim.one
  | succ n ih => rw [pow_succ];exact ih.mul hx
theorem Slow.of_sq (hT : Huge T) (hx : Slow T (x^2)) : Slow T x := by
  apply ((hT.slow Lim.one).add hT hx).of_abs_le
  apply le_trans _ (le_abs_self _)
  rw [← sq_abs]
  nlinarith [sq_nonneg (|x| - 1)]
theorem Slow.sum (hT : Huge T) {ι : Type*} {s : Finset ι} {f : ι → ℝ*}
    (hf : ∀ i ∈ s, Slow T (f i)) : Slow T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hT.slow Lim.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add hT (ih fun j h => hf j (Finset.mem_insert_of_mem h))

theorem slow_or_inv (hT : Huge T) (x : ℝ*) : Slow T x ∨ Slow T x⁻¹ := by
  rcases le_total |x| 1 with h|h
  · exact .inl (hT.slow (Lim.one.of_abs_le h))
  · exact .inr (hT.slow (Lim.one.of_abs_le (by rw [abs_inv];exact inv_le_one_of_one_le₀ h)))

theorem Huge.not_slow (hT : Huge T) : ¬Slow T T := by
  intro h
  have hn := h 2
  rw [abs_of_pos hT.pos, sq] at hn
  exact (mul_lt_mul_of_pos_right (hT Lim.one) hT.pos).not_ge (by simpa using hn)

theorem Small.zero : Small T 0 := fun _ _ => by simpa using Std.zero.near
theorem Small.neg (hx : Small T x) : Small T (-x) := fun s hs => by simpa using (hx hs).neg
theorem Small.add (hx : Small T x) (hy : Small T y) : Small T (x+y) :=
  fun s hs => by simpa only [mul_add,add_zero] using (hx hs).add (hy hs)
theorem Small.sub (hx : Small T x) (hy : Small T y) : Small T (x-y) := by
  rw [sub_eq_add_neg];exact hx.add hy.neg
theorem Small.mul (hx : Small T x) (hy : Slow T y) : Small T (x*y) := by
  intro s hs
  rw [mul_comm x y, ← mul_assoc]
  exact hx (hs.mul hy)
theorem Slow.mul_small (hx : Slow T x) (hy : Small T y) : Small T (x*y) := by
  rw [mul_comm];exact hy.mul hx
theorem Small.tiny (hx : Small T x) (hT : Huge T) : Tiny x := by
  simpa using hx (hT.slow Lim.one)
theorem Small.slow (hx : Small T x) (hT : Huge T) : Slow T x := hT.slow (hx.tiny hT).lim

theorem small_of_inv (hT : Huge T) (hn : ¬Slow T x⁻¹) : Small T x := by
  intro s hs
  by_cases h : s = 0
  · subst s
    simpa using Std.zero.near
  have hu : ¬Lim (s*x)⁻¹ := by
    intro hl
    apply hn
    have hh := hs.mul (hT.slow hl)
    rwa [mul_inv, mul_inv_cancel_left₀ h] at hh
  have h : Huge |(s*x)⁻¹| := huge_of_nonneg (abs_nonneg _) fun he =>
    hu (he.of_abs_le le_rfl)
  have hi := h.inv
  rw [abs_inv, inv_inv] at hi
  rcases le_total 0 (s*x) with hp|hp
  · rwa [abs_of_nonneg hp] at hi
  · rw [abs_of_nonpos hp] at hi; simpa using hi.neg

theorem not_small_iff (hT : Huge T) : ¬Small T x ↔ x ≠ 0 ∧ Slow T x⁻¹ := by
  refine ⟨fun h => ⟨fun he => h (he ▸ Small.zero),
    Classical.byContradiction fun hn => h (small_of_inv hT hn)⟩, ?_⟩
  rintro ⟨h,h'⟩ hs
  have hh := hs h'
  rw [inv_mul_cancel₀ h] at hh
  exact one_ne_zero (Std.one.near.eq hh)

theorem Small.of_sq (hx : Small T (x^2)) (hT : Huge T) : Small T x := by
  by_contra h
  obtain ⟨hn,hs⟩ := (not_small_iff hT).mp h
  exact (not_small_iff hT).mpr ⟨pow_ne_zero _ hn,by rw [← inv_pow];exact hs.sq⟩ hx

theorem Huge.small_inv (hT : Huge T) : Small T T⁻¹ :=
  small_of_inv hT (by rw [inv_inv]; exact hT.not_slow)

theorem Small.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ*}
    (hf : ∀ i ∈ s, Small T (f i)) : Small T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Small.zero (T := T))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add (ih fun j h => hf j (Finset.mem_insert_of_mem h))

end CubicMin
