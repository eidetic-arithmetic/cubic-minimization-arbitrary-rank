import CubicComponentHeight
import CubicSmallFeasibleCells
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace CubicRationalComponentHeight
open Polynomial CubicDeformedBox CubicComponentHeight OneRecessionDirection CubicPolyhedra
open scoped BigOperators
variable {n : ℕ}

theorem denominator_dvd (F : ℤ[X]) (q : ℚ) (h : (F.map (Int.castRingHom ℝ)).IsRoot (q:ℝ)) :
    (q.den:ℤ) ∣ F.leadingCoeff := by
  have a : aeval q F=0 := by
    apply (Rat.cast_injective (α:=ℝ))
    rw [Rat.cast_zero,aeval_def]
    change (Rat.castHom ℝ) (F.eval₂ (Int.castRingHom ℚ) q)=0
    rw [hom_eval₂]
    rw [show (Rat.castHom ℝ).comp (Int.castRingHom ℚ)=Int.castRingHom ℝ from Subsingleton.elim ..]
    exact (eval_map ..).symm.trans h
  let d : ℤ := IsFractionRing.den ℤ q
  let u : ℤ := IsFractionRing.num ℤ q
  have rep : (u:ℚ)/d=q := IsFractionRing.mk'_num_den' ℤ q
  have e : Rat.divInt u d=q := (Rat.intCast_div_eq_divInt u d).symm.trans rep
  have dvd : (q.den:ℤ)∣d := e ▸ Rat.den_dvd u d
  exact dvd_trans dvd (den_dvd_of_is_root a)

theorem denominator_bound (F : ℤ[X]) (ne : F≠0) (H : ℤ) (size : ∀ k,|F.coeff k|≤H)
    (q : ℚ) (h : (F.map (Int.castRingHom ℝ)).IsRoot (q:ℝ)) : (q.den:ℤ)≤H := by
  have div := Int.natAbs_dvd_natAbs.mpr (denominator_dvd F q h)
  have lc : F.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr ne
  have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr lc) div
  have v : (q.den:ℤ)≤|F.leadingCoeff| := by
    rw [←Int.natCast_natAbs]; exact_mod_cast (show q.den≤F.leadingCoeff.natAbs by simpa using hb)
  exact v.trans (size F.natDegree)

theorem simultaneous (q : Fin n → ℚ) (u : V n) (eq : ∀ i,(q i:ℝ)=u i) (cube : u∈box n)
    (H : ℕ) (b : ∀ i,(q i).den≤H) :
    ∃ (v : Point n) (d : ℕ),0<d ∧ d≤H^n ∧ (∀ i,(v i:ℝ)=(d:ℝ)*u i) ∧ ∀ i,|v i|≤(H:ℤ)^n := by
  let d := denominator q
  have p : 0<d := Finset.prod_pos (fun i _ => (q i).den_pos)
  have z : d≤H^n := by
    calc d=∏ i,(q i).den := rfl
         _≤∏ _i : Fin n,H := Finset.prod_le_prod' (fun i _ => b i)
         _=_ := by simp
  have E (i) : (integral q i:ℝ)=(d:ℝ)*u i := by
    have e : ((integral q i):ℝ)=(q i:ℝ)*(d:ℝ) := by exact_mod_cast integral_eq q i
    rw [e,eq,mul_comm]
  refine ⟨integral q,d,p,z,E,fun i => ?_⟩
  have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (cube.1 i)
  have bd := mul_le_mul_of_nonneg_left (cube.2 i) (Nat.cast_nonneg (α:=ℝ) d)
  have R : |(integral q i:ℝ)|≤(H:ℝ)^n := by rw [E,abs_of_nonneg nn]; simpa using bd.trans (by simpa using (show (d:ℝ)≤(H:ℝ)^n by exact_mod_cast z))
  exact_mod_cast R

end CubicRationalComponentHeight
