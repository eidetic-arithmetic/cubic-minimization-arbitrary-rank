import Squares.HeightRounding

/-!
From four scalar comparisons at one abscissa to the uniform lower bound for
every real choice of free coordinates above it. The endpoint grid is translated.
-/
noncomputable section
namespace Squares.One.Normal
variable {I K R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [Fintype I] [Fintype K] {F : Normal I K R} {z : K → R} {p : I → R}
  {s t m : R}

/-- The worst signs of q and c among the four tests. -/
def Margin (F : Normal I K R) (z : K → R) (p : I → R) (s : R) : Prop :=
  |F.adjustedQ z| * s^2 + 2 * |F.adjustedC z| * s + bil F.A p p ≤ F.a/2*s^4

theorem of_four (checks : ∀ i ∈ ({-1, 1} : Set R), ∀ j ∈ ({-1, 1} : Set R),
    i * F.adjustedQ z*s^2 + 2*j*F.adjustedC z*s + bil F.A p p ≤ F.a/2*s^4) :
    F.Margin z p s := by
  have sign (x : R) : ∃ v ∈ ({-1,1} : Set R), |x| = v*x := by
    rcases le_total 0 x with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h, neg_one_mul]⟩
  obtain ⟨i,hi,e⟩ := sign (F.adjustedQ z)
  obtain ⟨j,hj,g⟩ := sign (F.adjustedC z)
  unfold Margin
  rw [e,g,← mul_assoc 2 j]
  exact checks i hi j hj

theorem loss {a q c A : R} (hs : 0 < s) (ht : s ≤ t) (ha : 0 ≤ a)
    (hA : 0 ≤ A) (h : |q| * s^2 + 2 * |c| * s + A ≤ a/2*s^4) :
    q*s*t + (s+t)*c + A ≤ a/2*s^2*t^2 := by
  have ht' := hs.trans_le ht
  have h1 := mul_le_mul_of_nonneg_left h ht'.le
  have h2 : 0 ≤ (t-s)*(a/2*s^3*t + |c| * s + A) :=
    mul_nonneg (sub_nonneg.mpr ht) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self q) (show 0 ≤ s^2*t by positivity)
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self c) (show 0 ≤ s*(s+t) by positivity)
  apply le_of_mul_le_mul_left _ hs
  linarith only [h1,h2,h3,h4]

theorem comparison (hz : F.Centers z) (hp : F.Solves z p)
    (hA : ∀ v, 0 ≤ bil F.A v v) (ha : 0 ≤ F.a) (hs : 0 < s) (ht : s ≤ t)
    (test : F.Margin z p s) (v : I → R) (u : K → R) :
    t^2 * (F.value s (times s v) (shift s u z) + F.a/2*s^2*(t-s)) ≤
      s^2 * F.value t (times t v) (shift t u z) := by
  have bound := loss hs ht ha (hA p) test
  have sq := hA (shift (s*t) v p)
  have inside : F.a/2*s^2*t^2 ≤ (F.a+bil F.A v v)*s^2*t^2 -
      (F.adjustedQ z + 2*F.adjustedR z v)*s*t - (s+t)*F.adjustedC z := by
    linarith only [bound, sq, complete hp v s t]
  have h := mul_le_mul_of_nonneg_left inside (sub_nonneg.mpr ht)
  linarith only [h, compare hz v u s t]

variable [FloorRing R] [DecidableEq I] [DecidableEq K]
  {w₀ : I → R} {u₀ : K → R}

theorem lower_bound (hz : F.Centers z) (hp : F.Solves z p)
    (hA : ∀ v, 0 ≤ bil F.A v v) (ha : 0 ≤ F.a) (hs : 0 < s) (ht : s ≤ t)
    (test : F.Margin z p s)
    (h₁ : ∀ i, 0 ≤ F.diagonal s i) (h₂ : ∀ i, 0 ≤ F.C i i)
    (grid : F.GridBound s m w₀ u₀) (w : I → R) (u : K → R) :
    t^2 * (m - F.trace s / 4 + F.a/2*s^2*(t-s)) ≤ s^2 * F.value t w u := by
  let v := fun i => w i / t
  let y := fun i => (u i + z i) / t
  have ht' := (hs.trans_le ht).ne'
  have ev : times t v = w := by
    funext i
    exact mul_div_cancel₀ _ ht'
  have ey : shift t y z = u := by
    funext i
    simp only [shift,y, mul_div_cancel₀ _ ht',add_sub_cancel_right]
  have h := comparison hz hp hA ha hs ht test v y
  rw [ev,ey] at h
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_left (add_le_add_left (F.real_bound grid h₁ h₂ _ _) _) (sq_nonneg _)

/-- Any threshold, with no positivity assumption on the endpoint minimum.
The extra comparison with zero is essential when clearing the ratio. -/
theorem exclude (hz : F.Centers z) (hp : F.Solves z p)
    (hA : ∀ v, 0 ≤ bil F.A v v) (ha : 0 ≤ F.a) (hs : 0 < s) (ht : s+1 ≤ t)
    (test : F.Margin z p s)
    (h₁ : ∀ i, 0 ≤ F.diagonal s i) (h₂ : ∀ i, 0 ≤ F.C i i)
    (grid : F.GridBound s m w₀ u₀) {L : R}
    (cut : max 0 L < m - F.trace s / 4 + F.a/2*s^2) (w : I → R) (u : K → R) :
    L < F.value t w u := by
  have st : s ≤ t := by linarith only [ht]
  have h := lower_bound hz hp hA ha hs st test h₁ h₂ grid w u
  have inc := le_mul_of_one_le_right (show 0 ≤ F.a/2*s^2 by positivity)
    (show 1 ≤ t-s by linarith only [ht])
  have hcut : max 0 L < m - F.trace s / 4 + F.a/2*s^2*(t-s) := by
    linarith only [inc,cut]
  have hm := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hs.le st 2) (le_max_left (0:R) L)
  apply lt_of_le_of_lt (le_max_right 0 L)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
  exact hm.trans_lt ((mul_lt_mul_of_pos_left hcut (pow_pos (hs.trans_le st) _)).trans_le h)

end Squares.One.Normal
