import Squares.PadLift
import Squares.Parity

/-! Positive scaling of the unpadded cost preserves images and finiteness.
For an even scale, free parity already obstructs a section at two values. -/
namespace Squares.Pads
variable {d e : ℕ} {R : Type} [CommRing R]

def trim (z : Point d R) : Point d R := { z with pad := fun _ => 0 }

def scaled (B : Circuit d e) (s K n : R) (z : Point d R) :=
  s*B.cubic K n (trim z) + padCost z.pad

theorem expand (B : Circuit d e) (s K n : R) (z : Point d R) :
    scaled B s K n z = s*(K^2*B.energy n z-z.x) + padCost z.pad := by
  unfold scaled Circuit.cubic
  have he : B.energy n (trim z) = B.energy n z := rfl
  rw [he]
  simp [trim,padCost]

theorem solution (B : Circuit d e) (s K n x : R) {a : Fin d → R}
    (hu : a B.input = n) (he : ∀ j, B.lin (entries a) j = 0) (r : Fin 4 → R) :
    scaled B s K n {exactPoint x a with pad := r} = s*(cost e K a-x)+padCost r := by
  change s*B.cubic K n (exactPoint x a)+padCost r = _
  rw [exact_value B _ _ _ _ hu he]

variable {B : Circuit d e} {s K n : ℤ} {bd : Bool}

def level (B : Circuit d e) (s K n : ℤ) (bd : Bool) (U : Set ℤ) :=
  {z | z.On bd ∧ scaled B s K n z ∈ U}

theorem compare (hd : 2 ≤ d) (hK : 6 ≤ K) (hs : 0 < s) (hn : ¬ B.Accepts n)
    {z : Point d ℤ} (hz : z.On bd) :
    B.cubic K n z ≤ scaled B s K n z := by
  have ht : (trim z).On bd := hz
  have h := nonmember_nonnegative hd hK hn ht
  have eq : B.cubic K n z = B.cubic K n (trim z) + padCost z.pad := by
    have ep : B.energy n (trim z) = B.energy n z := rfl
    rw [Circuit.cubic,Circuit.cubic,ep]
    simp [trim,padCost]
    ring
  rw [eq,scaled]
  exact add_le_add_left (le_mul_of_one_le_left h hs) _

theorem low (hs : 0 < s) {z : Point d ℤ} (hz : z.On bd) (hl : scaled B s K n z < 0) :
    1 ≤ z.x ∧ B.cubic K n (trim z) ≤ (trim z).x := by
  have hp : 0 ≤ padCost z.pad := sumSq_nonneg _
  have h : B.cubic K n (trim z) < 0 := by
    by_contra! hh
    exact hl.not_ge (add_nonneg (mul_nonneg hs.le hh) hp)
  have ht : (trim z).On bd := hz
  have he := B.lower K n ht.2.1
  have hx : (trim z).x = z.x := rfl
  omega

theorem parity (hd : 2 ≤ d) (hK : 6 ≤ K) (hs : 0 < s) (even : 2 ∣ s)
    {z w : Point d ℤ} (hz : z.On bd) (hw : w.On bd)
    (hz' : scaled B s K n z < 0) (hw' : scaled B s K n w < 0)
    (hv : 2 ∣ z.s.v (.lift .one)-w.s.v (.lift .one))
    (hp : ∀ i, 2 ∣ z.pad i-w.pad i) (two : 2 ∣ K) :
    4 ∣ scaled B s K n z - scaled B s K n w := by
  have read (u : Point d ℤ) (h : u.On bd) (h' : scaled B s K n u < 0) :
      u.s.v (.lift .one) = u.x := by
    obtain ⟨hx,he⟩ := low hs h h'
    have hh := (decode hd (show (trim u).On bd from h) hK hx he).2.2.1 .one
    change u.s.v (.lift .one) = u.x*u.s.v (.data .one) at hh
    rwa [h.1,mul_one] at hh
  rw [read z hz hz',read w hw hw'] at hv
  rw [expand,expand,add_sub_add_comm,← mul_sub,sub_sub_sub_comm,← mul_sub]
  apply dvd_add
  · exact (show (4 : ℤ) = 2*2 by decide) ▸ mul_dvd_mul even
      (dvd_sub (dvd_mul_of_dvd_left (dvd_pow two (by decide : 2 ≠ 0)) _) hv)
  rw [padCost,padCost,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => Digits.four_sq (hp i)

end Squares.Pads
