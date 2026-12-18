import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightDisc

/-! The two roots cannot have equal positive powers. Their order discriminants differ by a nonsquare. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard


private theorem integer_case (x : Trip) (h : x.norm = 1) (hb : x.b = 0) (hc : x.c = 0) :
    x.a = 1 := by
  simp only [Trip.norm,hb,hc] at h
  ring_nf at h
  nlinarith [sq_nonneg (x.a-1), mul_nonneg (sq_nonneg (x.a-1)) (sq_nonneg (x.a+1))]

theorem no_scalar (x : Trip) (h : x.norm = 1) (R : Roots)
    (hx : 1 < atRoot x R.r) (m n : ℤ) (he : m*atRoot x R.r = n) : m = 0 := by
  let t : Trip := ⟨m*x.a-n,m*x.b,m*x.c⟩
  have ht : atRoot t R.r = 0 := by
    simp only [t,atRoot]
    push_cast
    unfold atRoot at he
    linarith
  obtain ⟨_,hb,hc⟩ := at_zero R t ht
  by_contra hm
  have ex := (mul_eq_zero.mp hb).resolve_left hm
  have ey := (mul_eq_zero.mp hc).resolve_left hm
  simp [atRoot,integer_case x h ex ey,ex,ey] at hx

theorem disjoint_powers (R : Roots) (n k : ℕ) (hn : 0 < n) : R.r^n ≠ R.s^k := by
  intro he
  let x := Trip.power n
  let y := Second.power k
  have hx : x.norm = 1 := (Trip.power_data n).2
  have hy : Second.norm y = 1 := (Second.power_data k).2
  have hxy : atRoot y R.s = atRoot x R.r := by rw [at_b,at_a,he]
  have hgt : 1 < atRoot x R.r := by
    rw [at_a]
    exact one_lt_pow₀ (by linarith [R.rlo]) hn.ne'
  have ha := char_a R x
  have hb := char_b R y
  rw [hx] at ha
  rw [hy,hxy] at hb
  have hz : ((traceA x:ℝ)-traceB y)*atRoot x R.r = (quadA x:ℝ)-quadB y := by
    apply mul_left_cancel₀ (show atRoot x R.r ≠ 0 by linarith)
    linarith
  have htr : traceA x = traceB y := by
    apply sub_eq_zero.mp
    apply no_scalar x hx R hgt _ (quadA x-quadB y)
    push_cast
    exact hz
  have hq : quadA x = quadB y := by
    rw [htr,sub_self,zero_mul] at hz
    exact_mod_cast (sub_eq_zero.mp hz.symm)
  have hd := disc_a x
  rw [htr,hq,hx,← hy,disc_b] at hd
  have hd' := cross_zero (x.b^3-x.b*x.c^2-x.c^3)
    (y.b^3+2*y.b^2*y.c+y.b*y.c^2-y.c^3) (by linarith)
  obtain ⟨h₁,h₂⟩ := index_zero x.b x.c hd'.1
  simp [atRoot,integer_case x hx h₁ h₂,h₁,h₂] at hgt

theorem roots_independent (R : Roots) (n k i l : ℕ) (h : n ≠ i) :
    n*R.a-k*R.b-(i*R.a-l*R.b) ≠ 0 := by
  have aux (u v w z : ℕ) (hu : u < v) (he : v*R.a-w*R.b-(u*R.a-z*R.b) = 0) :
      False := by
    have hh : (u:ℝ)*R.a < v*R.a :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hu) R.a_pos
    have hz : z < w := by
      by_contra! hw
      have hf : (w:ℝ)*R.b ≤ z*R.b :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hw) R.b_pos.le
      linarith
    have hf : ((v-u:ℕ):ℝ)*R.a = ((w-z:ℕ):ℝ)*R.b := by
      rw [Nat.cast_sub hu.le,Nat.cast_sub hz.le]
      linarith
    have ee := congrArg Real.exp hf
    rw [Roots.a,Roots.b,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log (by linarith [R.rlo] : 0 < R.r),
      Real.exp_log (by linarith [R.slo] : 0 < R.s)] at ee
    exact disjoint_powers R (v-u) (w-z) (by omega) ee
  intro he
  rcases lt_or_gt_of_ne h with hh|hh
  · exact aux n i l k hh (by linarith)
  · exact aux i n k l hh he

end CubicMin.Height
