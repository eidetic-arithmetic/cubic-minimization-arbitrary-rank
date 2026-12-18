import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightTrace
import Mathlib.Data.ZMod.Basic

/-! Three elementary integral descent lemmas for the two cubic discriminants and the first norm. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard


private theorem even_norm (a b c : ℤ) (h : (Trip.mk a b c).norm = 0) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have aux : ∀ x y z : ZMod 2, x^3 + 2*x^2*z - x*y^2 - 3*x*y*z +
      x*z^2 + y^3 - y*z^2 + z^3 = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by decide
  simp only [Trip.norm] at h
  have e := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at e
  have h' := aux a b c e
  simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] using h'

theorem norm_zero (a b c : ℤ) (h : (Trip.mk a b c).norm = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  by_cases e : a = 0 ∧ b = 0 ∧ c = 0
  · exact e
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := even_norm a b c h
  subst a b c
  have hz' : (Trip.mk x y z).norm = 0 := by
    simp only [Trip.norm] at h ⊢
    linarith
  obtain ⟨rfl,rfl,rfl⟩ := norm_zero x y z hz'
  norm_num
termination_by a.natAbs+b.natAbs+c.natAbs
decreasing_by
  omega

theorem index_zero (b c : ℤ) (h : b^3-b*c^2-c^3 = 0) : b = 0 ∧ c = 0 := by
  by_cases e : b = 0 ∧ c = 0
  · exact e
  have aux : ∀ x y : ZMod 2, x^3-x*y^2-y^3 = 0 → x = 0 ∧ y = 0 := by decide
  have he := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at he
  have hp := aux b c he
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] at hp
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hp
  subst b c
  obtain ⟨rfl,rfl⟩ := index_zero x y (by linarith)
  norm_num
termination_by b.natAbs+c.natAbs
decreasing_by
  omega

theorem cross_zero (a b : ℤ) (h : 23*a^2 = 31*b^2) : a = 0 ∧ b = 0 := by
  by_cases e : a = 0 ∧ b = 0
  · exact e
  have aux : ∀ x y : ZMod 3, 23*x^2 = 31*y^2 → x = 0 ∧ y = 0 := by decide
  have he := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at he
  have hp := aux a b he
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] at hp
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hp
  subst a b
  obtain ⟨rfl,rfl⟩ := cross_zero x y (by linarith)
  norm_num
termination_by a.natAbs+b.natAbs
decreasing_by
  omega

end CubicMin.Height
