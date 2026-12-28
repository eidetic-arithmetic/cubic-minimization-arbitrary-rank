import Squares.Rigidity

/-! Strict convexity for the entire free block at once, strict convexity
for the two squared coordinates on the boundary, and strict height growth.
The interpolation identities are valid over any commutative ring. -/

namespace Squares

variable {d e : ℕ} {R : Type} [CommRing R]

def mix (a b x y : R) := a*x + b*y
def interp (a x y : R) := mix a (1-a) x y
def gap (a u v w : R) := interp a u v - a*(1-a)*w

def Table.mix (a b : R) (s r : Table d R) : Table d R :=
  ⟨fun i => Squares.mix a b (s.v i) (r.v i), fun i => Squares.mix a b (s.p i) (r.p i),
    fun i => Squares.mix a b (s.u i) (r.u i), fun i => Squares.mix a b (s.q i) (r.q i),
    fun i => Squares.mix a b (s.w i) (r.w i)⟩

/-- Both free blocks are evaluated at the base coordinates of z. -/
def combine (a b : R) (z y : Point d R) : Point d R :=
  ⟨z.x,z.m,z.t,Table.mix a b z.s y.s, fun i => mix a b (z.pad i) (y.pad i)⟩

def boundary (z : Point d R) (x m : R) : Point d R := {z with x := x, m := m, t := x^2+m^2}

def weight (s : Table d R) := ∑ i, (s.v i ^ 2 + s.p i ^ 2)

theorem mix_report (C : Circuit d e) (s r : Table d R) (a b : R) (i : Report d e) :
    C.report (Table.mix a b s r) i = mix a b (C.report s i) (C.report r i) := by
  cases i with
  | small k => cases k <;> simp [Circuit.report, small, Table.mix, mix]
  | gate j =>
    simp only [Circuit.report, Circuit.lin, Table.mix, mix, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  | _ => simp only [Circuit.report, step, Table.mix, mix]; ring

theorem mix_moving (C : Circuit d e) (s r : Table d R) (a b n : R) :
    C.moving n (Table.mix a b s r) = mix a b (C.moving n s) (C.moving n r) := by
  unfold Circuit.moving Table.mix mix
  ring

theorem square_gap (a x y : R) :
    mix a (1-a) x y ^ 2 = gap a (x^2) (y^2) (mix 1 (-1) x y ^ 2) := by
  unfold gap interp mix
  ring

theorem gap_add (a x y z u v w : R) :
    gap a x y z + gap a u v w = gap a (x+u) (y+v) (z+w) := by
  unfold gap interp mix
  ring

theorem sum_gap {I : Type} [Fintype I] (a : R) (u v w : I → R) :
    ∑ i, gap a (u i) (v i) (w i) =
      gap a (∑ i, u i) (∑ i, v i) (∑ i, w i) := by
  simp only [gap, interp, mix, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem free_guard (x m t a v p u q w v' p' u' q' w' : R) :
    guard x m t (interp a v v') (interp a p p') (interp a u u') (interp a q q')
      (interp a w w') = gap a (guard x m t v p u q w) (guard x m t v' p' u' q' w')
        (guard x m t (mix 1 (-1) v v') (mix 1 (-1) p p') (mix 1 (-1) u u')
          (mix 1 (-1) q q') (mix 1 (-1) w w')) := by
  unfold gap interp guard mix
  ring

theorem free_gap (C : Circuit d e) (K n a : R) (z y : Point d R)
    (hx : y.x = z.x) (hm : y.m = z.m) (ht : y.t = z.t) :
    C.cubic K n (combine a (1-a) z y) = gap a (C.cubic K n z) (C.cubic K n y)
      (C.directionCost K n (combine 1 (-1) z y)) := by
  have col (i) : (combine a (1-a) z y).col i =
      gap a (z.col i) (y.col i) ((combine 1 (-1) z y).col i) := by
    simp only [Point.col, hx, hm, ht, combine, Table.mix]
    exact free_guard _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have rep (i) : C.report (combine a (1-a) z y).s i ^ 2 =
      gap a (C.report z.s i ^ 2) (C.report y.s i ^ 2)
      (C.report (combine 1 (-1) z y).s i ^ 2) := by
    simp only [combine, mix_report, square_gap]
  have mov : C.moving n (combine a (1-a) z y).s ^ 2 =
      gap a (C.moving n z.s ^ 2) (C.moving n y.s ^ 2)
      (C.moving n (combine 1 (-1) z y).s ^ 2) := by
    simp only [combine, mix_moving, square_gap]
  have pad : padCost (combine a (1-a) z y).pad =
      gap a (padCost z.pad) (padCost y.pad) (padCost (combine 1 (-1) z y).pad) := by
    simp only [padCost, combine, square_gap, sum_gap]
  have one : (combine a (1-a) z y).x = z.x := rfl
  simp only [Circuit.cubic, Circuit.directionCost, Circuit.energy, Circuit.core, col, rep,
    mov, pad, sum_gap, gap_add, one, hx]
  unfold gap interp mix
  ring

theorem height_change (C : Circuit d e) (K n : R) (z : Point d R) (h : R) :
    C.cubic K n {z with t := h} - C.cubic K n z = K^2 * (h-z.t) * weight z.s := by
  have col (i) : ({z with t := h} : Point d R).col i =
      z.col i + (h-z.t)*(z.s.v i^2 + z.s.p i^2) := by
    simp only [Point.col, guard]
    ring
  simp only [Circuit.cubic, Circuit.energy, Circuit.core, col, Finset.sum_add_distrib,
    ← Finset.mul_sum, weight]
  ring

theorem reverse_gap (C : Circuit d e) (K n a : R) (z : Point d R) (x m x' m' : R) :
    C.cubic K n (boundary z (interp a x x') (interp a m m')) =
    gap a (C.cubic K n (boundary z x m)) (C.cubic K n (boundary z x' m'))
      (K^2 * ((x-x')^2+(m-m')^2) * weight z.s) := by
  have col (i) : (boundary z (interp a x x') (interp a m m')).col i =
      gap a ((boundary z x m).col i) ((boundary z x' m').col i)
        (((x-x')^2+(m-m')^2) * (z.s.v i^2 + z.s.p i^2)) := by
    simp only [Point.col, guard, boundary, gap, interp, mix]
    ring
  simp only [Circuit.cubic, Circuit.energy, Circuit.core, col, sum_gap, ← Finset.mul_sum, weight]
  simp only [boundary, gap, interp, mix]
  ring

section Ordered
variable [LinearOrder R] [IsStrictOrderedRing R]

theorem unit_weight (s : Table d R) (h1 : s.v (.data .one) = 1) : 1 ≤ weight s := by
  have h := charge (fun i => s.v i ^ 2 + s.p i ^ 2)
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (.data .one)
  rw [h1, one_pow] at h
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h

theorem height_strict (C : Circuit d e) (K n : R) (z : Point d R) (h : R)
    (hK : K ≠ 0) (h1 : z.s.v (.data .one) = 1) (hh : z.t < h) :
    C.cubic K n z < C.cubic K n {z with t := h} := by
  rw [← sub_pos, height_change]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hK) (sub_pos.mpr hh))
    (lt_of_lt_of_le zero_lt_one (unit_weight z.s h1))

theorem gap_lt {a x y v : R} (h : 0 < a) (h' : a < 1) (hv : 0 < v) :
    gap a x y v < interp a x y :=
  sub_lt_self _ (mul_pos (mul_pos h (sub_pos.mpr h')) hv)

theorem reverse_strict (C : Circuit d e) (K n a : R) (z : Point d R) (x m x' m' : R)
    (hK : K ≠ 0) (h1 : z.s.v (.data .one) = 1) (ha : 0 < a) (ha' : a < 1)
    (hne : x ≠ x' ∨ m ≠ m') :
    C.cubic K n (boundary z (interp a x x') (interp a m m')) <
      interp a (C.cubic K n (boundary z x m)) (C.cubic K n (boundary z x' m')) := by
  rw [reverse_gap]
  apply gap_lt ha ha'
  apply mul_pos _ (lt_of_lt_of_le zero_lt_one (unit_weight z.s h1))
  apply mul_pos (sq_pos_of_ne_zero hK)
  rcases hne with hx|hm
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hm))

theorem free_strict (C : Circuit d e) (K n a : R) (z y : Point d R)
    (hK : K ≠ 0) (ha : 0 < a) (ha' : a < 1)
    (h1 : z.s.v (.data .one) = 1) (h2 : y.s.v (.data .one) = 1)
    (h : z.x^2 + z.m^2 ≤ z.t) (hx : y.x = z.x) (hm : y.m = z.m) (ht : y.t = z.t)
    (hne : z.s ≠ y.s ∨ z.pad ≠ y.pad) :
    C.cubic K n (combine a (1-a) z y) < interp a (C.cubic K n z) (C.cubic K n y) := by
  rw [free_gap C K n a z y hx hm ht]
  apply gap_lt ha ha'
  apply positive_definite C n _ hK
  · simp [combine,Table.mix,mix,h1,h2]
  · rintro ⟨hs,hp⟩
    have eq {I : Type} {u v : I → R} (h : ∀ i, mix 1 (-1) (u i) (v i) = 0) : u = v := by
      funext i
      apply sub_eq_zero.mp
      simpa [mix, sub_eq_add_neg] using h i
    have he : z.s = y.s := by
      have hpin (i : Slot d) : pin (0 : R) i = 0 := by
        cases i with
        | data k => cases k <;> rfl
        | _ => rfl
      have hv : z.s.v = y.s.v := eq fun i => by
        simpa [blank, hpin, combine, Table.mix] using congrArg (fun t => t.v i) hs
      have hp' : z.s.p = y.s.p := eq fun i => congrArg (fun t => t.p i) hs
      have hu : z.s.u = y.s.u := eq fun i => congrArg (fun t => t.u i) hs
      have hq : z.s.q = y.s.q := eq fun i => congrArg (fun t => t.q i) hs
      have hw : z.s.w = y.s.w := eq fun i => congrArg (fun t => t.w i) hs
      change Table.mk z.s.v z.s.p z.s.u z.s.q z.s.w = _
      rw [hv,hp',hu,hq,hw]
    exact hne.elim (fun f => f he) (fun f => f (eq (congrFun hp)))
  · exact h

end Ordered
end Squares
