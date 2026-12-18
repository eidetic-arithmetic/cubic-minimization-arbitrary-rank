import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardPeriod
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Lemmas

/-! A linear reading of a modular square, with a common invertible factor for every wire. -/

set_option autoImplicit false
namespace CubicMin.Hard
namespace Trip

def tr (w : Trip) : ℤ := 3*w.a+2*w.c
def quad (w : Trip) : ℤ := 3*w.a^2 + 4*w.a*w.c - w.b^2 - 3*w.b*w.c + w.c^2

theorem norm_scale (H : ℤ) (w : Trip) :
    (scale H w).norm = 1 + H*(tr w + H*(quad w + H*w.norm)) := by
  simp only [norm, tr, quad, scale]
  ring

theorem quad_mod {m : ℤ} {w h : Trip} {k : ℤ} (ha : w.a ≡ k*h.a [ZMOD m])
    (hb : w.b ≡ k*h.b [ZMOD m]) (hc : w.c ≡ k*h.c [ZMOD m]) :
    quad w ≡ k^2*quad h [ZMOD m] := by
  have he := (((((ha.pow 2).mul_left 3).add ((ha.mul_left 4).mul hc)).sub
    (hb.pow 2)).sub ((hb.mul_left 3).mul hc)).add (hc.pow 2)
  apply he.trans
  apply congrArg (fun x : ℤ => x % _)
  unfold quad
  ring

theorem two_coprime {k : ℤ} (h : 2 ∣ k-1) (j : ℕ) : IsCoprime (dyad j) k := by
  obtain ⟨a,ha⟩ := h
  have hp : IsCoprime (2:ℤ) k := ⟨-a,1,by omega⟩
  exact (show IsCoprime (4:ℤ) k from hp.pow_left (m := 2)).mul_left hp.pow_left

theorem quad_odd {h : Trip} (hh : valid h) : 2 ∣ quad h - 1 := by
  have he := quad_mod (m := 2) (w := h) (h := ⟨0,0,1⟩) (k := 1)
    (by rw [Int.modEq_iff_dvd]; obtain ⟨a,b,c⟩ := hh; simp only; omega)
    (by rw [Int.modEq_iff_dvd]; obtain ⟨a,b,c⟩ := hh; simp only; omega)
    (by rw [Int.modEq_iff_dvd]; obtain ⟨a,b,c⟩ := hh; simp only; omega)
  exact he.symm.dvd

/-- The wire has two quotient coordinates. All its constraints except the norm are linear. -/
structure Wire where
  w : Trip
  q : ℤ
  t : ℤ

def Wire.linear (Y : Wire) (H z : ℤ) : Prop :=
  (scale H Y.w).nn ∧ Y.w.c = z + H*Y.q ∧ -tr Y.w = H*Y.t

def Wire.live (Y : Wire) (H z : ℤ) : Prop :=
  Y.linear H z ∧ (scale H Y.w).norm = 1

theorem Wire.bound {Y : Wire} {z : ℤ} {j : ℕ} (hy : Y.linear (dyad j) z) :
    1 ≤ (scale (dyad j) Y.w).norm := by
  apply (classify _ hy.1 _).1
  intro he
  have ha := hy.1
  have heq : 1 + dyad j*Y.w.a = 0 := by
    simp only [scale, nn] at ha he
    omega
  unfold dyad at heq
  rw [mul_assoc] at heq
  omega

theorem Wire.exists_live (j : ℕ) (z : ℤ) : ∃ Y : Wire, Y.live (dyad j) z := by
  obtain ⟨h, hh, hd⟩ := generator j
  obtain ⟨a,b,e⟩ := two_coprime hd.2.2 j
  let k := ((b*z) % dyad j).toNat
  obtain ⟨w,hw,_,_,hc⟩ := step_scale k j h hh
  have hp := power_data (k*period j)
  rw [hw] at hp
  have hk : (k:ℤ) ≡ b*z [ZMOD dyad j] := by
    change ((↑(((b*z) % dyad j).toNat) : ℤ) % dyad j) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (dyad_pos j).ne'), Int.emod_emod]
  have hc' : w.c ≡ z [ZMOD dyad j] := by
    refine (hc.trans (hk.mul_right h.c)).trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨a*z,?_⟩
    linear_combination -z * e
  obtain ⟨q,hq⟩ := hc'.symm.dvd
  have hn := hp.2
  rw [norm_scale] at hn
  have hv : tr w + dyad j * (quad w + dyad j*w.norm) = 0 :=
    (mul_eq_zero.mp (show dyad j * _ = 0 from add_right_injective (1:ℤ) (hn.trans
      (add_zero _).symm))).resolve_left (dyad_pos j).ne'
  exact ⟨⟨w,q,quad w + dyad j*w.norm⟩, ⟨hp.1,by simp only; omega,by simp only; omega⟩,hp.2⟩

theorem Wire.read {Y : Wire} {j : ℕ} {z : ℤ} {h : Trip}
    (hh : power (period j) = scale (dyad j) h) (hy : Y.live (dyad j) z) :
    h.c^2 * Y.t ≡ quad h * z^2 [ZMOD dyad j] := by
  obtain ⟨⟨hp,hq,ht⟩,hn⟩ := hy
  have hne : (scale (dyad j) Y.w).a + (scale (dyad j) Y.w).b +
      (scale (dyad j) Y.w).c ≠ 0 := by
    intro he
    simp only [scale, nn] at hp he
    have heq : 1 + dyad j*Y.w.a = 0 := by omega
    unfold dyad at heq
    rw [mul_assoc] at heq
    omega
  obtain ⟨n,en⟩ := (classify _ hp hne).2 hn
  obtain ⟨k,ek⟩ := exact_period n j _ en.symm
  rw [mul_comm] at ek
  obtain ⟨w, hw, ha, hb, hc⟩ := step_scale k j h hh
  rw [ek, hw] at en
  obtain rfl : Y.w = w := scale_inj (dyad_pos j) en
  have hn' : tr Y.w + dyad j * (quad Y.w + dyad j * Y.w.norm) = 0 := by
    rw [norm_scale] at hn
    apply (mul_eq_zero.mp (show dyad j * (tr Y.w + dyad j *
      (quad Y.w + dyad j * Y.w.norm)) = 0 by omega)).resolve_left (dyad_pos j).ne'
  have hu : Y.t = quad Y.w + dyad j * Y.w.norm :=
    mul_left_cancel₀ (dyad_pos j).ne' (by omega)
  have ht' : Y.t ≡ quad Y.w [ZMOD dyad j] := by
    rw [hu, Int.modEq_iff_dvd, sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hz : z ≡ (k:ℤ)*h.c [ZMOD dyad j] := by
    apply Int.ModEq.trans _ hc
    rw [Int.modEq_iff_dvd, hq, add_sub_cancel_left]
    exact dvd_mul_right _ _
  apply ((ht'.trans (quad_mod ha hb hc)).mul_left (h.c^2)).trans
  apply Int.ModEq.trans _ ((hz.pow 2).mul_left (quad h)).symm
  apply congrArg (fun x : ℤ => x % _)
  ring

end Trip

end CubicMin.Hard
