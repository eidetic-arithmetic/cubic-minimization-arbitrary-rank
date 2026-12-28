import Squares.Decoder
import Squares.Section

/-! Strict positivity of the quadratic form of the free directions
and rigidity at the zero base follow from the same homogeneous calculation. -/

namespace Squares

variable {d e : ℕ} {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def pin (a : R) : Slot d → R
  | .data .one => a
  | _ => 0

def blank (a : R) (d : ℕ) : Table d R := ⟨pin a, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

def start (d : ℕ) (p : Fin 4 → R) : Point d R := ⟨0, 0, 0, blank 1 d, p⟩

omit [IsStrictOrderedRing R] in
theorem start_on (d : ℕ) (p : Fin 4 → R) (bd : Bool) : (start d p).On bd := by
  simp [start, Point.On, blank, pin]

theorem sq_le_zero {x : R} (h : x^2 ≤ 0) : x = 0 :=
  sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

theorem pad_eq_zero {p : Fin 4 → R} (h : padCost p ≤ 0) : p = fun _ => 0 := by
  funext i
  exact sq_le_zero ((charge (fun j => p j ^ 2) (fun _ => sq_nonneg _) i).trans h)

variable {C : Circuit d e} {z : Point d R} {n K : R}

theorem exact_null (ht : z.x^2 + z.m^2 ≤ z.t) (h : C.energy n z = 0)
    (hx : z.x * z.s.v (.data .one) = 0) :
    z.s = blank (z.s.v (.data .one)) d ∧ z.m * z.s.v (.data .one) = 0 := by
  have cr (i) := C.controls n ht i
  have p (i) := sub_eq_zero.mp (sq_le_zero ((cr i).p.trans_eq h))
  have u (i) := sub_eq_zero.mp (sq_le_zero ((cr i).u.trans_eq h))
  have q (i) := sub_eq_zero.mp (sq_le_zero ((cr i).q.trans_eq h))
  have w (i) := sub_eq_zero.mp (sq_le_zero ((cr i).w.trans_eq h))
  have checks (j) := sq_le_zero ((C.report_le n ht j).trans_eq h)
  have vc (i j) : z.s.v (.data (cell i j)) = 0 := by
    cases i with
    | none => exact checks (.small (.digit j))
    | some k => exact checks (.small (.prod k j))
  have vx (a : Entry d) : z.x * z.s.v (.data a) = 0 := by
    cases a with
    | one => exact hx
    | digit i => rw [show z.s.v (.data (.digit i)) = 0 from checks (.small (.digit i)), mul_zero]
    | prod i j => rw [show z.s.v (.data (.prod i j)) = 0 from checks (.small (.prod i j)), mul_zero]
  have step0 (i : Row d) (j : Fin d) :
      z.h i j = z.x * z.h i (j.val+1) := by
    have hs := checks (.step i j)
    simp only [Circuit.report, step, vc, u, sub_zero] at hs
    simpa only [Point.h, pos_fin] using sub_eq_zero.mp hs
  have down (i : Row d) (k : ℕ) (hk : k ≤ d) : z.x * z.h i k = 0 := by
    induction hk using Nat.decreasingInduction with
    | self => simpa [Point.h] using vx (top i)
    | of_succ k hk ih =>
      have he : z.h i k = 0 := (step0 i ⟨k,hk⟩).trans ih
      rw [he, mul_zero]
  have row (i : Row d) (j : Fin d) : z.s.v (.horner i j) = 0 := by
    simpa only [Point.h, pos_fin] using (step0 i j).trans (down i (j.val+1) j.isLt)
  have v : z.s.v = pin (z.s.v (.data .one)) := by
    funext i
    cases i with
    | horner i j => exact row i j
    | data a =>
      cases a with
      | one => rfl
      | digit i => exact checks (.small (.digit i))
      | prod i j => exact checks (.small (.prod i j))
    | lift a =>
      have h1 := sub_eq_zero.mp (show z.s.v (.lift a) - z.s.u (.data a) = 0 from
        checks (.lifted a))
      exact h1.trans ((u _).trans (vx a))
  have hd : 0 < d := Nat.zero_lt_of_lt C.input.isLt
  have hm : z.m * z.s.v (.data .one) = 0 := by
    have hr := checks (.last none)
    simp only [Circuit.report, top, p, pos, dite_eq_left hd, row, zero_sub, neg_eq_zero] at hr
    exact hr
  have pp : z.s.p = fun _ => 0 := by
    funext i
    rw [p, v]
    cases i with
    | data a => cases a <;> simp [pin, hm]
    | horner | lift => simp [pin]
  have uu : z.s.u = fun _ => 0 := by
    funext i
    rw [u, v]
    cases i with
    | data a => cases a <;> simp [pin, hx]
    | horner | lift => simp [pin]
  have qq : z.s.q = fun _ => 0 := by funext i; rw [q, pp, mul_zero]
  have ww : z.s.w = fun _ => 0 := by funext i; rw [w, pp, mul_zero]
  refine ⟨?_, hm⟩
  exact congrArg₂ (fun (a : Slot d → R) (b : Slot d → R) =>
    Table.mk a b z.s.u z.s.q z.s.w) v pp |>.trans (by rw [uu, qq, ww]; rfl)

def Circuit.directionCost (C : Circuit d e) (K n : R) (z : Point d R) :=
  K^2 * C.energy n z + padCost z.pad

theorem vanish_direction {C : Circuit d e} (ht : z.x^2 + z.m^2 ≤ z.t)
    (hK : K ≠ 0) (h : C.directionCost K n z ≤ 0) :
    C.energy n z = 0 ∧ z.pad = fun _ => 0 := by
  have hE := C.energy_nonneg n ht
  have hP : 0 ≤ padCost z.pad := sumSq_nonneg _
  have hpos := sq_pos_of_ne_zero hK
  have h0 := mul_nonneg hpos.le hE
  unfold Circuit.directionCost at h
  have hm : K^2 * C.energy n z = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hm).resolve_left hpos.ne', pad_eq_zero (by linarith)⟩

/-- All free components are varied together. The constant slot of a direction is zero. -/
theorem positive_definite (C : Circuit d e) (n : R) (ht : z.x^2 + z.m^2 ≤ z.t)
    (hK : K ≠ 0) (h1 : z.s.v (.data .one) = 0)
    (hn : ¬ (z.s = blank 0 d ∧ z.pad = fun _ => 0)) : 0 < C.directionCost K n z := by
  by_contra! h
  obtain ⟨hE,hP⟩ := vanish_direction ht hK h
  have h0 := (exact_null ht hE (by rw [h1, mul_zero])).1
  rw [h1] at h0
  exact hn ⟨h0,hP⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem start_value (C : Circuit d e) (K n : R) (p : Fin 4 → R) :
    C.cubic K n (start d p) = padCost p := by
  have hd : 0 < d := Nat.zero_lt_of_lt C.input.isLt
  have hcol (i) : (start d p).col i = 0 := by simp [Point.col, start, blank, guard]
  have hr (i) : C.report (start d p).s i = 0 := by
    cases i with
    | small a => cases a <;> simp [Circuit.report, start, blank, small, pin]
    | step i j => cases i <;> simp [Circuit.report, start, blank, step, pin, cell]
    | _ => simp [Circuit.report, start, blank, step, pin, pos, hd, Circuit.lin]
  simp only [Circuit.cubic, Circuit.energy, Circuit.core, hcol, hr, Finset.sum_const_zero]
  simp [Circuit.moving, start, blank, pin]

theorem origin_rigidity {K n : ℤ} {C : Circuit d e} {z : Point d ℤ} {bd : Bool}
    (hd : 2 ≤ d) (hK : 6 ≤ K) (hn : ¬ C.Accepts n) (hz : z.On bd)
    (h : C.cubic K n z ≤ 0) : z = start d (fun _ => 0) := by
  have hx : z.x = 0 := by
    have hl := C.lower K n hz.2.1
    by_cases hp : 1 ≤ z.x
    · have hu := nonmember_cutoff hd hK hn hz hp
      omega
    · omega
  have hdir : C.directionCost K n z ≤ 0 := by
    simpa [Circuit.cubic, Circuit.directionCost, hx] using h
  obtain ⟨hE,hP⟩ := vanish_direction hz.2.1 (by omega) hdir
  obtain ⟨hs,hm⟩ := exact_null hz.2.1 hE (by rw [hx, zero_mul])
  rw [hz.1, mul_one] at hm
  rw [hz.1] at hs
  have ht := C.slack_le n hz.2.1 hz.1
  have ht' := hz.2.1
  rw [hx, hm, hE] at ht
  rw [hx, hm] at ht'
  have ht0 : z.t = 0 := by linarith
  exact (show z = Point.mk z.x z.m z.t z.s z.pad from rfl).trans
    (by rw [hx, hm, ht0, hs, hP]; rfl)

end Squares
