import Squares.Corrections

/-!
The positive-cube comparison in the unsplit rational space. Singular A
causes no division. The correction z lies in its kernel, and p completes
a square with respect to A. The only denominators used are positive heights.
-/
noncomputable section
namespace Squares.One.Pencil
variable {V : Type} [AddCommGroup V] [Module ℚ V] (P : Pencil V)

def adjQ (x : ℤ) (z : V) := P.q x - 2*P.l x z
def adjC (x : ℤ) (z : V) := P.c x - P.r x z

variable {P} {x : ℤ} {s t : ℚ} {z p : V}

theorem along (hz : P.A z = 0) (hp : P.A p + P.base x z = P.r x) (v : V) (t : ℚ) :
    P.val x t (t • v - z) =
      (P.a+P.A v v)*t^3 + (P.b x + 2*P.l x v + P.base x v v)*t^2 +
      (P.adjQ x z + 2*P.A p v)*t + P.adjC x z := by
  rw [val_eq]
  simp only [adjQ,adjC,← hp,map_sub,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,smul_eq_mul,P.sa p z,P.sa v z,P.base_sym x v z,hz,LinearMap.zero_apply]
  ring

def Small (P : Pencil V) (x : ℤ) (z p : V) (s : ℚ) :=
  |P.adjQ x z| * s^2 + 2*|P.adjC x z| * s + P.A p p ≤ P.a/2*s^4

theorem compare (hz : P.A z = 0) (hp : P.A p + P.base x z = P.r x)
    (hA : Form.Nonneg P.A) (ha : 0 < P.a) (hs : 0 < s) (ht : s ≤ t)
    (test : P.Small x z p s) (v : V) :
    t^2 * (P.val x s (s • v - z) + P.a/2*s^2*(t-s)) ≤
      s^2 * P.val x t (t • v - z) := by
  have loss := Normal.loss hs ht ha.le (hA p) test
  have sq := hA ((s*t) • v - p)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    P.sa v p] at sq
  have inner : 0 ≤ (P.a/2 + P.A v v)*s^2*t^2 -
      (P.adjQ x z + 2*P.A p v)*s*t - (s+t)*P.adjC x z := by
    linarith only [loss,sq]
  rw [along hz hp,along hz hp]
  linarith only [mul_nonneg (sub_nonneg.mpr ht) inner]

theorem exclude (hz : P.A z = 0) (hp : P.A p + P.base x z = P.r x)
    (hA : Form.Nonneg P.A) (ha : 0 < P.a) (hs : 0 < s) (ht : s+1 ≤ t)
    (test : P.Small x z p s) {L : ℚ}
    (cut : ∀ v, max 0 L < P.val x s v + P.a/2*s^2) (w : V) :
    L < P.val x t w := by
  have st : s ≤ t := by linarith only [ht]
  have tp := hs.trans_le st
  let v := t⁻¹ • (w+z)
  have e : t • v - z = w := by simp only [v,smul_inv_smul₀ tp.ne',add_sub_cancel_right]
  have h := compare hz hp hA ha hs st test v
  rw [e] at h
  have inc := le_mul_of_one_le_right (show 0 ≤ P.a/2*s^2 by positivity)
    (show 1 ≤ t-s by linarith only [ht])
  have big : max 0 L < P.val x s (s • v - z) + P.a/2*s^2*(t-s) := by
    linarith only [inc,cut (s • v - z)]
  have hm := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hs.le st 2) (le_max_left (0:ℚ) L)
  apply lt_of_le_of_lt (le_max_right 0 L)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
  exact hm.trans_lt ((mul_lt_mul_of_pos_left big (pow_pos tp _)).trans_le h)

end Squares.One.Pencil
