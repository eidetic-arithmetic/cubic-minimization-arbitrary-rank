import Squares.Extended
import Squares.LeadZero

/-!
A comparison with the ordinary decoder. The added error is written first
as a nonnegative sum. Its cubic expansion follows separately.
-/
noncomputable section
namespace Squares.One.Readings
open Joint
variable {I : Type} {D : Set (I → ℤ)} (S : Readings D)
    {d e : ℕ} (C : Circuit d e) (n : ℤ)

def ordinary (z : Joint I d → ℤ) :=
  let x := S.X (base z)
  let m := S.M (base z)
  view z x m (x^2 + m^2)

def gap (z : Joint I d → ℤ) :=
  S.T (base z) - (S.a*(S.X (base z))^2 + S.b*(S.M (base z))^2)

def miss (z : Joint I d → ℤ) := S.X (base z) - S.N * Joint.price z

def bump (a b g : ℤ) (p : Point d ℤ) (i : Slot d) :=
  let s := p.s
  g*((s.v i)^2+(s.p i)^2) +
    (a-1)*((s.u i-p.x*s.v i)^2+(s.q i-p.x*s.p i)^2) +
    (b-1)*((s.p i-p.m*s.v i)^2+(s.w i-p.m*s.p i)^2)

def extra [Fintype I] (z : Joint I d → ℤ) :=
  (∑ i, bump S.a S.b (S.gap z) (S.ordinary z) i) +
    ∑ j, (S.R (base z) j)^2

def domain (D : Set (I → ℤ)) (d : ℕ) := {z : Joint I d → ℤ | base z ∈ D}

theorem on_ordinary (z : Joint I d → ℤ) : (S.ordinary z).On true :=
  ⟨one _ _ _ _,le_rfl,fun _ => rfl⟩

theorem gap_nonneg {z : Joint I d → ℤ} (hz : z ∈ domain D d) : 0 ≤ S.gap z :=
  sub_nonneg.mpr (S.bound _ hz)

theorem bump_le (z : Joint I d → ℤ) (i : Slot d) :
    S.gap z * (((S.ordinary z).s.v i)^2+((S.ordinary z).s.p i)^2) ≤
      bump S.a S.b (S.gap z) (S.ordinary z) i := by
  have ha : 0 ≤ S.a-1 := by have := S.pa; omega
  have hb : 0 ≤ S.b-1 := by have := S.pb; omega
  unfold bump
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

variable [Fintype I]

def value (z : Joint I d → ℤ) : ℤ :=
  C.cubic 6 n (S.ordinary z) + 36*(S.extra z+(S.miss z)^2) + S.X (base z) - Joint.price z

theorem costs {z : Joint I d → ℤ} (hz : z ∈ domain D d) :
    S.gap z + (∑ i, (S.R (base z) i)^2) ≤ S.extra z := by
  have hg := S.gap_nonneg hz
  have nonneg (i) : 0 ≤ bump S.a S.b (S.gap z) (S.ordinary z) i :=
    le_trans (by positivity) (S.bump_le z i)
  apply add_le_add_left
  apply le_trans _ (charge _ nonneg (.data .one))
  apply le_trans _ (S.bump_le z _)
  rw [(S.on_ordinary z).1,one_pow,mul_add,mul_one]
  exact le_add_of_nonneg_right (by positivity)

theorem comparison {z : Joint I d → ℤ} (hz : z ∈ domain D d) :
    C.cubic 6 n (S.ordinary z) + S.extra z + (S.miss z)^2 ≤ S.N*S.value C n z := by
  have hp : 0 ≤ S.extra z := (add_nonneg (S.gap_nonneg hz) (sumSq_nonneg _)).trans (S.costs hz)
  have hl : -S.X (base z) ≤ C.cubic 6 n (S.ordinary z) :=
    C.lower 6 n (S.on_ordinary z).2.1
  have hm := (neg_le_abs (S.miss z)).trans (abs_le_square _)
  have hN : 0 ≤ S.N-1 := by have := S.pn; omega
  have h₁ := mul_nonneg hN (show 0 ≤ C.cubic 6 n (S.ordinary z)+S.X (base z) by omega)
  have h₂ := mul_nonneg hN (add_nonneg hp (sq_nonneg (S.miss z)))
  have he : S.miss z = S.X (base z)-S.N*Joint.price z := rfl
  unfold value
  linarith only [h₁,h₂,hm,he,hp,sq_nonneg (S.miss z)]

end Squares.One.Readings
