import CubicTernaryTranslationMatrix
import CubicPuncturedKernel
import CubicTernaryTracePresentation
namespace CubicTernaryShortTranslation
open CubicPolyhedra CubicIntegerJets CubicTernaryTranslationMatrix CubicEssentialContact
open CubicDeformedBox CubicCriticalQuartic CubicPenaltyLimit CubicIntegralChart
open CubicFieldQuadraticJet TernaryAffineDescent TernarySlices OneRecessionDirection CubicSingularJoins

theorem exists_shift (g : Input 3) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (core : Core g S)
    (j : Fin 3) (d : V 3) (hd : d∈locus (test g j)) :
    ∃ w : Weights,jet (objective g) w=quadraticCoefficients (objective g) := by
  have co := core.1.2.2.2.2.1
  have cop : CubicSecondOrder.copositive (objective g) := fun y h => (CubicGeometricJets.leading g y) ▸ co y h
  obtain ⟨sg,_⟩ := CubicQuaternaryContactField.singular_at g j cop d hd
  obtain ⟨c,gr,q,one⟩ := (CubicCriticalQuartic.zero _ _ _ (co d hd.1.1)).mp hd.2
  have large : CubicTwoSupportHeight.width S≤CubicShortConeDirection.multiplier*(S+1) :=
    (CubicCriticalSupport.twelve S).trans (Nat.mul_le_mul_right _ (by decide : 12≤CubicShortConeDirection.multiplier))
  have pos := CubicCriticalSupport.ternary g S _ m large core.1 d ⟨hd.1,j,one⟩ c gr q
  have independent := CubicTernaryContactField.independent g S m core j d hd
  have zero (w) : CubicFieldQuadraticJet.value d (jet (objective g) w)=0 := by
    rw [jet_value,←CubicTernaryContactField.deriv_eq,CubicTwoControlCones.derivative_polar,sg]
  obtain ⟨w,u,e⟩ := decompose_at (objective g) d (pos 0).ne' independent zero
    (CubicTernaryContactField.jet_injective g core.2.1) (quadraticCoefficients (objective g))
  have low : TernarySecondOrder.quad (objective g) d=0 :=
    (CubicTernaryContactField.quad_same _ _).symm.trans ((CubicGeometricJets.quadratic g d).symm.trans q)
  have h := congrArg (CubicFieldQuadraticJet.value d) e
  rw [map_add,zero,zero_add,complement_value,quadratic_value,low] at h
  have v := independent u ((mul_eq_zero.mp h).resolve_left (pos 0).ne')
  exact ⟨w,by simpa only [v,map_zero,add_zero] using e⟩

def row (g : Input 3) (h : Fin 6) : Point 4 := Fin.cons (-column g h) (matrix g h)
def bits (S : ℕ) := 72*(S+3)

theorem eq_row (g : Input 3) (x : Point 4) (h : Fin 6) :
    (CubicShortKernel.pair (row g h) x:ℚ)=jet (objective g) (fun i => (x i.succ:ℚ)) h -
      (x 0:ℚ)*quadraticCoefficients (objective g) h := by
  rw [jet_eq,←low_eq]; simp [CubicShortKernel.pair,row,Fin.sum_univ_succ]; ring

theorem short (g : Input 3) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (full : Full g)
    (w : Weights) (shift : jet (objective g) w=quadraticCoefficients (objective g)) :
    ∃ (D : ℤ) (s : Point 3),0<D ∧ D≤(2:ℤ)^bits S ∧ (∀ i,|s i|≤(2:ℤ)^bits S) ∧
      jet (objective g) (rational s)=(D:ℚ) • quadraticCoefficients (objective g) := by
  let N : ℤ := denominator w
  let u : Point 4 := Fin.cons N (integral w)
  have positive : 0<u 0 := by change (0:ℤ)<(denominator w:ℕ); exact_mod_cast Finset.prod_pos (fun i _ => (w i).den_pos)
  have e : (fun i : Fin 3 => (u i.succ:ℚ))=(N:ℚ) • w := by
    funext i; change ((integral w i:ℤ):ℚ)=(N:ℚ)*w i
    rw [integral_eq,mul_comm]; rfl
  have ker (h) : CubicShortKernel.pair (row g h) u=0 := by
    have p := eq_row g u h; rw [e,map_smul,shift] at p; change (_:ℚ)= (N:ℚ)*_ -(N:ℚ)*_ at p; rw [sub_self] at p; exact_mod_cast p
  have fit (h i) : |row g h i|≤(2:ℤ)^(S+2) := by
    have lim : 3*CubicPolarChart.mass g≤(2:ℤ)^(S+2) := by rw [pow_add]; norm_num; linarith only [m,show 0≤(2:ℤ)^S by positivity]
    refine Fin.cases ?_ (fun j => ?_) i
    · change |-column g h|≤_; rw [abs_neg]; exact (heights g h 0).2.trans (m.trans (pow_le_pow_right₀ (by decide) (by omega)))
    · exact (heights g h j).1.trans lim
  have no (x : Point 4) (hx : ∀ h,CubicShortKernel.pair (row g h) x=0) (zero : CubicShortKernel.pair (axisZ 0) x=0) : x=0 := by
    have z : x 0=0 := by simpa [CubicShortKernel.pair,axisZ,ite_mul] using zero
    have j0 : jet (objective g) (fun i : Fin 3 => (x i.succ:ℚ))=0 := by
      funext h; have p := eq_row g x h; rw [hx,z] at p; simpa using p.symm
    have tail := CubicTernaryContactField.jet_injective g full (j0.trans (map_zero _).symm)
    funext i; refine Fin.cases z (fun l => ?_) i
    have h : (x l.succ:ℚ)=0 := congrFun tail l; exact_mod_cast h
  obtain ⟨v,vp,vb,pr⟩ := CubicPuncturedKernel.short (row g) (axisZ 0) (S+2) fit no 0 u positive ker
  let s (i : Fin 3) := v i.succ
  have rel (i : Fin 3) : (u 0:ℚ)*(s i:ℚ)=(v 0:ℚ)*(u i.succ:ℚ) := by
    exact_mod_cast (by rw [mul_comm (u 0),pr,mul_comm] : u 0*s i=v 0*u i.succ)
  have vals : rational s=(v 0:ℚ) • w := by
    funext i; change (s i:ℚ)=(v 0:ℚ)*w i
    apply mul_left_cancel₀ (by exact_mod_cast positive.ne' : (u 0:ℚ)≠0)
    have h := rel i; have eu := congrFun e i; change (u i.succ:ℚ)=(u 0:ℚ)*w i at eu; rw [eu] at h; linear_combination h
  refine ⟨v 0,s,vp,(le_abs_self _).trans (vb 0),fun i => vb i.succ,?_⟩
  rw [vals,map_smul,shift]
end CubicTernaryShortTranslation
