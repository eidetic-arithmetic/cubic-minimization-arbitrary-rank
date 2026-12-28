import Squares.Amplify

/-! The low-value test with all quantifiers, slots, end checks and gates. -/
namespace Squares

variable {d e : ℕ} {C : Circuit d e} {z : Point d ℤ} {B K n : ℤ} {bd : Bool}

/-- A priori information from charging terms. No table identities are presumed. -/
structure Charges (C : Circuit d e) (n : ℤ) (z : Point d ℤ) (B : ℤ) : Prop where
  nonneg : 0 ≤ B
  p : ∀ i, |z.s.p i - z.m * z.s.v i| ≤ B
  u : ∀ i, |z.s.u i - z.x * z.s.v i| ≤ B
  q : ∀ i, |z.s.q i - z.x * z.s.p i| ≤ B
  w : ∀ i, |z.s.w i - z.m * z.s.p i| ≤ B
  check : ∀ i, |C.report z.s i| ≤ B
  digit : ∀ i, z.digits i ^ 2 ≤ B
  moving : |C.moving n z.s| ≤ B

theorem Circuit.charges (C : Circuit d e) (n : ℤ) (ht : z.x^2 + z.m^2 ≤ z.t) :
    Charges C n z (C.energy n z) where
  nonneg := C.energy_nonneg n ht
  p i := (abs_le_square _).trans (C.controls n ht i).p
  u i := (abs_le_square _).trans (C.controls n ht i).u
  q i := (abs_le_square _).trans (C.controls n ht i).q
  w i := (abs_le_square _).trans (C.controls n ht i).w
  check i := (abs_le_square _).trans (C.report_le n ht i)
  digit i := C.report_le n ht (.small (.digit i))
  moving := (abs_le_square _).trans (C.moving_le n ht)

namespace Charges

theorem large (b : Charges C n z B) (hd : 2 ≤ d) (h1 : z.s.v (.data .one) = 1)
    (hx : 1 ≤ z.x) (hsize : 16*B ≤ z.x) : (z.x+4)*B < z.m := by
  apply bigMultiplier hd hx b.nonneg hsize (z.h none)
  · simpa [Point.h, top] using h1
  · intro k hk
    let j : Fin d := ⟨k,hk⟩
    have hv := (abs_le_square _).trans (b.digit j)
    have hu := b.u (pos none (k+1))
    have hr := b.check (.step none j)
    rw [abs_le] at hv hu hr
    change z.x * z.s.v (pos none (k+1)) - 3*B ≤ z.s.v (pos none j.val)
    rw [pos_fin]
    change -B ≤ z.s.v (.horner none j) - z.digits j - z.s.u (pos none (k+1)) ∧ _ at hr
    linarith only [hv.1, hu.1, hr.1]
  · have hp := b.p (.data .one)
    rw [h1, mul_one, abs_le] at hp
    have hr := b.check (.last none)
    change |z.h none 0 - z.s.p (.data .one)| ≤ B at hr
    rw [abs_le] at hr
    linarith only [hp.2, hr.2]

theorem steps (b : Charges C n z B) (hx : 1 ≤ z.x) (hm : (z.x+4)*B < z.m)
    (i : Row d) (j : Fin d) :
    z.h i j.val - z.s.v (.data (cell i j)) - z.x * z.h i (j.val+1) = 0 := by
  unfold Point.h
  rw [pos_fin]
  apply amplify hx hm (b.p (.horner i j)) (b.p (.data (cell i j)))
    (b.check (.stepP i j)) (b.q (pos i (j.val+1))) (b.p (pos i (j.val+1)))
  unfold Circuit.report step
  ring

theorem lifted (b : Charges C n z B) (hx : 1 ≤ z.x) (hm : (z.x+4)*B < z.m)
    (a : Entry d) : z.s.v (.lift a) = z.x * z.s.v (.data a) := by
  apply sub_eq_zero.mp
  apply amplify hx hm (b.p (.lift a)) (show |(0:ℤ)| ≤ B by simpa using b.nonneg)
    (b.check (.liftedP a)) (b.q (.data a)) (b.p (.data a))
  unfold Circuit.report
  ring

theorem ends (b : Charges C n z B) (hx : 1 ≤ z.x) (hsize : 16*B ≤ z.x)
    (hm : (z.x+4)*B < z.m) (i : Row d) :
    z.h i 0 = z.m * z.s.v (.data (top i)) := by
  symm
  apply sub_eq_zero.mp
  apply three_errors hx hsize (b.p (.lift (top i))) (b.check (.lastP i)) (b.u (pos i 0))
  unfold Circuit.report Point.h
  rw [b.lifted hx hm]
  ring

theorem products (b : Charges C n z B) (h1 : z.s.v (.data .one) = 1)
    (hx : 1 ≤ z.x) (hsize : 16*B ≤ z.x) (hm : (z.x+4)*B < z.m) (i j : Fin d) :
    z.s.v (.data (.prod i j)) = z.digits i * z.digits j := by
  have next (k : Fin d) (hk : z.h (some i) k = z.digits i * z.h none k) :
      z.h (some i) (k.val+1) = z.digits i * z.h none (k.val+1) ∧
      z.s.v (.data (.prod i k)) = z.digits i * z.digits k :=
    noCarry hx hsize (b.digit i) (b.digit k) (b.check (.small (.prod i k)))
      (b.steps hx hm (some i) k) (b.steps hx hm none k) hk
  have prefixEq (k : ℕ) (hk : k ≤ d) : z.h (some i) k = z.digits i * z.h none k := by
    induction k with
    | zero =>
      rw [b.ends hx hsize hm, b.ends hx hsize hm]
      simp [top, h1, Point.digits, mul_comm]
    | succ k ih =>
      exact (next ⟨k,hk⟩ (ih (by omega))).1
  exact (next j (prefixEq j.val j.isLt.le)).2

theorem solves (b : Charges C n z B) (h1 : z.s.v (.data .one) = 1)
    (hx : 1 ≤ z.x) (hsize : 16*B ≤ z.x) (hm : (z.x+4)*B < z.m) :
    C.Solves n z.digits := by
  have lift (a : Entry d) : z.s.v (.lift a) = z.x * entries z.digits a := by
    rw [b.lifted hx hm]
    cases a with
    | one => simp [entries, h1]
    | digit => rfl
    | prod i j => rw [b.products h1 hx hsize hm, entries]
  have bx : B < z.x := by omega
  constructor
  · have h := b.moving.trans_lt bx
    unfold Circuit.moving at h
    rw [lift, lift, entries, entries, mul_one, mul_comm n, ← mul_sub] at h
    exact sub_eq_zero.mp (multiple_zero h)
  · intro j
    have h := (b.check (.gate j)).trans_lt bx
    have eq : C.report z.s (.gate j) = z.x * C.lin (entries z.digits) j := by
      unfold Circuit.report Circuit.lin
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [lift]
      ring
    rw [eq] at h
    exact multiple_zero h

end Charges

theorem decode (hd : 2 ≤ d) (hz : z.On bd) (hK : 6 ≤ K) (hx : 1 ≤ z.x)
    (low : C.cubic K n z ≤ z.x) :
    C.Solves n z.digits ∧
    (∀ i j, z.s.v (.data (.prod i j)) = z.digits i * z.digits j) ∧
    (∀ a, z.s.v (.lift a) = z.x * z.s.v (.data a)) ∧
    (∀ i (j : Fin d), z.h i j.val - z.s.v (.data (cell i j)) - z.x * z.h i (j.val+1) = 0) ∧
    (∀ i, z.h i 0 = z.m * z.s.v (.data (top i))) := by
  have b := C.charges n hz.2.1
  have hsize := budget hz.2.1 hK low
  have hm := b.large hd hz.1 hx hsize
  exact ⟨b.solves hz.1 hx hsize hm, b.products hz.1 hx hsize hm, b.lifted hx hm,
    b.steps hx hm, b.ends hx hsize hm⟩

theorem nonmember_cutoff (hd : 2 ≤ d) (hK : 6 ≤ K) (hn : ¬ C.Accepts n)
    (hz : z.On bd) (hx : 1 ≤ z.x) : z.x < C.cubic K n z :=
  lt_of_not_ge fun h => hn ⟨_, (decode hd hz hK hx h).1⟩

end Squares
