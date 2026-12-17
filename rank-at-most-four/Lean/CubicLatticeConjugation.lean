import CubicFieldUnit
import TernaryUnitDescent

/-! An integral power of a unit acts in every full-rank rational coordinate
lattice, including affine cosets. The adjugate gives the integer lift. -/
namespace CubicLatticeConjugation
open Matrix IntegralUnitPeriod TernaryUnitDescent
open NumberField
open scoped NumberField

theorem principal_power {n : ℕ} (U : (Mat n)ˣ) (d : ℤ) (hd : d≠0) :
    ∃ m : ℕ, 0 < m ∧ ∃ J : Mat n, (U : Mat n)^m = 1 + d • J := by
  let D := d.natAbs
  have hD : D≠0 := Int.natAbs_ne_zero.mpr hd
  letI : NeZero D := ⟨hD⟩
  let φ : Mat n →+* Matrix (Fin n) (Fin n) (ZMod D) := (Int.castRingHom (ZMod D)).mapMatrix
  let V := Units.map φ.toMonoidHom U
  let m := orderOf V
  have hm : φ ((U:Mat n)^m)=1 := by
    simpa [V,m,map_pow] using congrArg (fun g : (Matrix (Fin n) (Fin n) (ZMod D))ˣ =>
      (g : Matrix (Fin n) (Fin n) (ZMod D))) (pow_orderOf_eq_one V)
  have hz (i j) : (D:ℤ) ∣ ((U:Mat n)^m) i j-(1:Mat n) i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).1
    rw [Int.cast_sub,sub_eq_zero]
    have h := congrFun (congrFun (hm.trans (map_one φ).symm) i) j
    exact h
  have div (i j) : d ∣ ((U:Mat n)^m) i j-(1:Mat n) i j := by
    have h := hz i j
    change (d.natAbs:ℤ) ∣ _ at h
    rcases le_or_gt 0 d with hp|hn
    · simpa only [Int.natCast_natAbs,abs_of_nonneg hp] using h
    · simpa only [Int.natCast_natAbs,abs_of_neg hn,neg_dvd] using h
  choose J hJ using div
  refine ⟨m,orderOf_pos V,J,?_⟩
  ext i j; have h := hJ i j
  change _=(1:Mat n) i j+d*J i j
  linarith only [h]

def correction {n : ℕ} (A J : Mat n) := A.adjugate*J
def linear {n : ℕ} (A J : Mat n) := 1+correction A J*A
def shift {n : ℕ} (A J : Mat n) (c : Vec n) := (correction A J).mulVec c

theorem correction_eq {n : ℕ} (A J : Mat n) : A*correction A J=A.det • J := by
  rw [correction,← mul_assoc,A.mul_adjugate,Matrix.smul_mul,one_mul]

theorem commutes {n : ℕ} (A J : Mat n) : A*linear A J=(1+A.det • J)*A := by
  rw [linear,mul_add,add_mul,mul_one,one_mul,← mul_assoc,correction_eq]

theorem affine_eq {n : ℕ} (A J : Mat n) (c x : Vec n) :
    A.mulVec ((linear A J).mulVec x+shift A J c)+c=(1+A.det • J).mulVec (A.mulVec x+c) := by
  rw [Matrix.mulVec_add,shift,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,commutes,correction_eq,
    Matrix.mulVec_add,← Matrix.mulVec_mulVec,Matrix.add_mulVec (1:Mat n) _ c,Matrix.one_mulVec]
  abel

theorem real_mult (A B : Mat 3) (x : Fin 3 → ℝ) : realImage (A*B) x=realImage A (realImage B x) := by
  change ((Int.castRingHom ℝ).mapMatrix (A*B)).mulVec x=_
  rw [map_mul,← Matrix.mulVec_mulVec]; rfl

variable {K : Type*} [Field K] [NumberField K]

theorem lattice_unit (σ : K →+* ℝ) (hdeg : Module.finrank ℚ K=3)
    (e : Basis (Fin 3) ℤ (𝓞 K)) (A : Mat 3) (hA : A.det≠0) :
    ∃ (u : (𝓞 K)ˣ) (J : Mat 3),0<σ (u:K) ∧ σ (u:K)<1 ∧ Algebra.norm ℚ (u:K)=1 ∧
      (CubicFieldUnit.unitMatrix e u:Mat 3)=1+A.det • J := by
  obtain ⟨u,hp,hl,hn⟩ := CubicFieldUnit.contracting_unit σ hdeg.ge
  obtain ⟨m,hm,J,he⟩ := principal_power (CubicFieldUnit.unitMatrix e u) A.det hA
  refine ⟨u^m,J,?_,?_,?_,?_⟩
  · rw [NumberField.Units.coe_pow,map_pow]; exact pow_pos hp _
  · rw [NumberField.Units.coe_pow,map_pow]; exact pow_lt_one₀ hp.le hl (Nat.ne_of_gt hm)
  · rw [NumberField.Units.coe_pow,map_pow,hn,one_pow]
  · have hh : CubicFieldUnit.unitMatrix e (u^m)=(CubicFieldUnit.unitMatrix e u)^m :=
      map_pow (Units.map (Algebra.leftMulMatrix e).toMonoidHom) u m
    rw [hh,Units.val_pow_eq_pow_val]; exact he
end CubicLatticeConjugation
