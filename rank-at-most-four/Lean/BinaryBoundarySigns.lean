import BinaryCriticalRays

/-! Successive signs of a copositive binary cubic at a coordinate boundary. -/
namespace BinaryBoundarySigns
open BinaryCriticalRays IntegerLineOptimizer

private theorem nonnegative_at_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ x,0<x → 0≤f x) : 0≤f 0 := by
  have hc : IsClosed {x | 0≤f x} := isClosed_le continuous_const hf
  have hs : Set.Ioi (0:ℝ) ⊆ {x | 0≤f x} := fun x hx => hp x hx
  have hh := closure_minimal hs hc
  rw [closure_Ioi] at hh
  exact hh (Set.left_mem_Ici)

/-- For a y³+bxy²+cx²y+dx³, the first nonzero transverse
coefficient on the positive x axis is positive. -/
theorem at_x_axis (p : RatCubic) (hp : Copositive p) (hz : p.d=0) :
    0≤p.c ∧ (p.c=0 → 0≤p.b) := by
  have hq (t : ℝ) (ht : 0<t) : 0≤(p.a:ℝ)*t^2+p.b*t+p.c := by
    have h := hp 1 t zero_le_one ht.le
    have he : form p 1 t = t*((p.a:ℝ)*t^2+p.b*t+p.c) := by
      simp only [form,cubic,hz,Rat.cast_zero]; ring
    rw [he] at h
    exact nonneg_of_mul_nonneg_right h ht
  constructor
  · have h := nonnegative_at_zero (f:=fun t : ℝ => (p.a:ℝ)*t^2+p.b*t+p.c) (by fun_prop) hq
    simpa using h
  · intro hc
    have hl (t : ℝ) (ht : 0<t) : 0≤(p.a:ℝ)*t+p.b := by
      apply nonneg_of_mul_nonneg_right (a:=t) _ ht
      have h := hq t ht
      rw [hc,Rat.cast_zero] at h
      nlinarith
    have h := nonnegative_at_zero (f:=fun t : ℝ => (p.a:ℝ)*t+p.b) (by fun_prop) hl
    simpa using h

/-- Width of an integral shear which makes the new mixed coefficient positive. -/
def width (b c : ℚ) : ℕ := ⌈|b|/(2*c)⌉₊+1

theorem width_pos (b c : ℚ) : 0<width b c := Nat.zero_lt_succ _

theorem shift_mixed (b c : ℚ) (hc : 0≤c) (h0 : c=0 → 0<b) :
    0≤b+2*(width b c:ℚ)*c ∧ 0<b+2*(width b c:ℚ)*c+c := by
  rcases eq_or_lt_of_le hc with h | hc
  · have hb := h0 h.symm
    simp [← h,hb,hb.le]
  · have hden : 0<2*c := by positivity
    have hle : |b|/(2*c)≤(width b c:ℚ) := by
      apply (Nat.le_ceil _).trans
      exact_mod_cast (Nat.le_succ (⌈|b|/(2*c)⌉₊))
    have hmul := (div_le_iff₀ hden).1 hle
    have hneg := neg_abs_le b
    constructor <;> nlinarith

end BinaryBoundarySigns
