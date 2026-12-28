import Squares.Model

/-! Each single error is charged against the whole energy, including at slack zero. -/

namespace Squares

variable {d e : ℕ}

section Ordered

variable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {z : Point d R} {C : Circuit d e} {n K : R}

theorem guard_nonneg (x m t v p u q w : R) (h : x^2 + m^2 ≤ t) :
    0 ≤ guard x m t v p u q w := by
  rw [guard_eq]
  have : 0 ≤ t - x^2 - m^2 := by linarith
  positivity

theorem Point.col_nonneg (ht : z.x^2 + z.m^2 ≤ z.t) (i : Slot d) :
    0 ≤ z.col i := guard_nonneg _ _ _ _ _ _ _ _ ht

theorem sumSq_nonneg {I : Type} [Fintype I] (f : I → R) : 0 ≤ ∑ i, f i ^ 2 :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (f i))

theorem charge {I : Type} [Fintype I] (f : I → R) (hf : ∀ i, 0 ≤ f i) (j : I) :
    f j ≤ ∑ i, f i := Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ j)

theorem Circuit.energy_nonneg (C : Circuit d e) (n : R) (ht : z.x^2 + z.m^2 ≤ z.t) :
    0 ≤ C.energy n z :=
  add_nonneg (add_nonneg (Finset.sum_nonneg (fun i _ => z.col_nonneg ht i))
    (sumSq_nonneg (C.report z.s))) (sq_nonneg _)

theorem Circuit.lower (C : Circuit d e) (K n : R) (ht : z.x^2 + z.m^2 ≤ z.t) :
    -z.x ≤ C.cubic K n z := by
  have a := mul_nonneg (sq_nonneg K) (C.energy_nonneg n ht)
  have b := sumSq_nonneg z.pad
  unfold cubic padCost
  exact neg_le_sub_iff_le_add.mpr (by linarith)

theorem Circuit.report_le (C : Circuit d e) (n : R) (ht : z.x^2 + z.m^2 ≤ z.t)
    (i : Report d e) : C.report z.s i ^ 2 ≤ C.energy n z := by
  have h := charge (fun j => C.report z.s j ^ 2) (fun j => sq_nonneg _) i
  exact (h.trans (le_add_of_nonneg_left (Finset.sum_nonneg
    (fun j _ => z.col_nonneg ht j)))).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem Circuit.moving_le (C : Circuit d e) (n : R) (ht : z.x^2 + z.m^2 ≤ z.t) :
    C.moving n z.s ^ 2 ≤ C.energy n z :=
  le_add_of_nonneg_left (add_nonneg (Finset.sum_nonneg (fun i _ => z.col_nonneg ht i))
    (sumSq_nonneg (C.report z.s)))

theorem Circuit.col_le (C : Circuit d e) (n : R) (ht : z.x^2 + z.m^2 ≤ z.t)
    (i : Slot d) : z.col i ≤ C.energy n z :=
  ((charge z.col (z.col_nonneg ht) i).trans
    (le_add_of_nonneg_right (sumSq_nonneg (C.report z.s)))).trans
      (le_add_of_nonneg_right (sq_nonneg _))

structure ColBounds (z : Point d R) (i : Slot d) (B : R) : Prop where
  slack : (z.t - z.x^2 - z.m^2) * (z.s.v i ^ 2 + z.s.p i ^ 2) ≤ B
  p : (z.s.p i - z.m * z.s.v i)^2 ≤ B
  u : (z.s.u i - z.x * z.s.v i)^2 ≤ B
  q : (z.s.q i - z.x * z.s.p i)^2 ≤ B
  w : (z.s.w i - z.m * z.s.p i)^2 ≤ B

theorem Circuit.controls (C : Circuit d e) (n : R) (ht : z.x^2 + z.m^2 ≤ z.t)
    (i : Slot d) : ColBounds z i (C.energy n z) := by
  have h := C.col_le n ht i
  unfold Point.col at h
  rw [guard_eq] at h
  have hs : 0 ≤ (z.t - z.x^2 - z.m^2) * (z.s.v i ^ 2 + z.s.p i ^ 2) :=
    mul_nonneg (by linarith only [ht]) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hp := sq_nonneg (z.s.p i - z.m * z.s.v i)
  have hu := sq_nonneg (z.s.u i - z.x * z.s.v i)
  have hq := sq_nonneg (z.s.q i - z.x * z.s.p i)
  have hw := sq_nonneg (z.s.w i - z.m * z.s.p i)
  constructor <;> linarith only [h, hs, hp, hu, hq, hw]

theorem Circuit.slack_le (C : Circuit d e) (n : R)
    (ht : z.x^2 + z.m^2 ≤ z.t) (h1 : z.s.v (.data .one) = 1) :
    z.t - z.x^2 - z.m^2 ≤ C.energy n z := by
  have h := (C.controls n ht (.data .one)).slack
  rw [h1, one_pow] at h
  exact le_trans (le_mul_of_one_le_right (by linarith only [ht])
    (le_add_of_nonneg_right (sq_nonneg _))) h

theorem Circuit.energy_le (C : Circuit d e) (n : R) (ht : z.x^2 + z.m^2 ≤ z.t)
    (hK : 1 ≤ K) : C.energy n z ≤ C.cubic K n z + z.x := by
  have hk2 : 1 ≤ K^2 := by nlinarith
  have h := le_mul_of_one_le_left (C.energy_nonneg n ht) hk2
  have b := sumSq_nonneg z.pad
  unfold cubic padCost
  linarith only [h, b]

end Ordered

/-- On the integer lattice the energy itself bounds each absolute error.
No square roots are needed in the decoder. -/
theorem abs_le_square (x : ℤ) : |x| ≤ x^2 := by
  by_cases h : x = 0
  · simp [h]
  have h1 : 1 ≤ |x| := (abs_pos.mpr h : 0 < |x|)
  exact (le_mul_of_one_le_right (abs_nonneg x) h1).trans_eq (by rw [← sq, sq_abs])

theorem budget {C : Circuit d e} {z : Point d ℤ} {K n : ℤ}
    (ht : z.x^2 + z.m^2 ≤ z.t) (hK : 6 ≤ K) (h : C.cubic K n z ≤ z.x) :
    16 * C.energy n z ≤ z.x := by
  have hf := sumSq_nonneg z.pad
  have h32 : 32 ≤ K^2 := by nlinarith
  have hM := mul_le_mul_of_nonneg_right h32 (C.energy_nonneg n ht)
  unfold Circuit.cubic padCost at h
  linarith only [hM, hf, h]

end Squares
