import CubicTernaryTriangle
namespace CubicTernaryContactField
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicPenaltyLimit CubicCriticalQuartic
open CubicExactCriticalChart CubicEssentialContact CubicGeometricJets CubicCompactInequality CubicShiftedJets
open CubicCriticalTail CubicSecondOrder CubicSingularJoins TernaryLeading

private theorem low_eq (f : Objective 3) (v : Point 3) : CubicSecondOrder.lowQ f v=TernarySecondOrder.lowQ f v := by
  induction f with
  | nil => rfl
  | cons t f ih => rcases t with ⟨c,z⟩; cases z <;> simp [CubicSecondOrder.lowQ,TernarySecondOrder.lowQ,CubicSecondOrder.qTerm,TernarySecondOrder.qTerm] at ih ⊢ <;> exact ih

theorem deriv_eq (f : Objective 3) (x v : V 3) : CubicCriticalTail.derivH f x v=TernaryRationalZero.derivH f x v := by
  induction f with
  | nil => rfl
  | cons t f ih => rcases t with ⟨c,z⟩; cases z <;> simp [CubicCriticalTail.derivH,TernaryRationalZero.derivH,CubicCriticalTail.jetTerm,TernaryRationalZero.jetTerm] at ih ⊢ <;> exact ih

theorem quad_same (f : Objective 3) (v : V 3) : CubicSecondOrder.quad f v=TernarySecondOrder.quad f v := by
  induction f with
  | nil => rfl
  | cons t f ih => rcases t with ⟨c,z⟩; cases z <;> simp [CubicSecondOrder.quad,TernarySecondOrder.quad,CubicSecondOrder.monQ,TernarySecondOrder.monQ] at ih ⊢ <;> exact ih

theorem no_critical (g : Input 3) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (core : Core g S)
    (v : Point 3) (critical : TernaryCriticalTail.critical (objective g) v) : False := by
  obtain ⟨ne,nn,c,d,q⟩ := critical
  let X := CubicCriticalTail.castPoint v
  have nz : X≠0 := by intro e; apply ne; funext i; have h : (v i:ℝ)=0 := congrFun e i; exact_mod_cast h
  obtain ⟨r,pos,u,face,eq⟩ := CubicRegularBoundary.normalize X (fun i => by change (0:ℝ)≤v i; exact_mod_cast nn i) nz
  obtain ⟨j,top⟩ := face.2
  have E (i) : (v i:ℝ)=r*u i := congrFun eq i
  have R : (v j:ℝ)=r := by simpa [top] using E j
  have rational (i) : (((v i:ℚ)/(v j:ℚ):ℚ):ℝ)=u i := by
    push_cast; rw [R,E i]; exact mul_div_cancel_left₀ _ pos.ne'
  have form0 := lead_eq (objective g) v
  change (_:ℝ)=form (objective g) X at form0
  rw [eq,c,Rat.cast_zero,form_scale] at form0
  have lead : value (part 3 g) u=0 := (CubicGeometricJets.leading g u).trans ((mul_eq_zero.mp form0.symm).resolve_left (pow_ne_zero _ pos.ne'))
  have delta := CubicCriticalTail.delta_quad (objective g) v
  change (_:ℝ)=CubicCriticalTail.derivH (objective g) X 1 at delta
  rw [eq,scale_gradient] at delta
  have gd : CubicSecondOrder.lowQ (CubicDifferences.delta (objective g) 1) v=0 := (low_eq ..).trans d
  rw [gd,Rat.cast_zero] at delta
  have deriv := (CubicGeometricJets.gradient g u).trans ((mul_eq_zero.mp delta.symm).resolve_left (pow_ne_zero _ pos.ne'))
  have low := CubicSecondOrder.lowQ_eq (objective g) v
  change (_:ℝ)=CubicSecondOrder.quad (objective g) X at low
  rw [show X=r • u from eq,CubicCriticalTail.quad_scale] at low
  have small : r^2*CubicSecondOrder.quad (objective g) u≤0 := low ▸ (by exact_mod_cast (show CubicSecondOrder.lowQ (objective g) v≤0 by rwa [low_eq]))
  have qu : value (part 2 g) u≤0 := by rw [CubicGeometricJets.quadratic]; exact nonpos_of_mul_nonpos_right small (sq_pos_of_pos pos)
  have ex := core.1
  have box : u∈CubicDeformedBox.box 3 := ⟨fun i => (face.1 i).1,fun i => (face.1 i).2⟩
  have cop := ex.2.2.2.2.1
  have z := le_antisymm qu (ex.2.2.2.2.2.1 u box lead)
  have h : u∈locus (test g j) := ⟨box,(CubicCriticalQuartic.zero g j u (cop u box.1)).mpr ⟨lead,deriv,z,top⟩⟩
  exact ex.2.2.2.1 (CubicIsolatedContactHeight.short g (by decide) j S m cop (CubicTernaryTriangle.finite g core j) u h _ rational)

theorem independent (g : Input 3) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (core : Core g S)
    (j : Fin 3) (x : V 3) (hx : x∈locus (test g j)) :
    ∀ w : TernaryAffineDescent.Weights,TernaryAffineDescent.linearR w x=0 → w=0 := by
  classical
  have co := core.1.2.2.2.2.1
  have cop : TernarySecondOrder.copositive (objective g) := fun y h => (CubicGeometricJets.leading g y) ▸ co y h
  obtain ⟨c,d,q,top⟩ := (CubicCriticalQuartic.zero g j x (co x hx.1.1)).mp hx.2
  have cc := (CubicGeometricJets.leading g x).symm.trans c
  have der := (CubicGeometricJets.gradient g x).symm.trans d
  have quad := (CubicGeometricJets.quadratic g x).symm.trans q
  have adv : TernaryCriticalTail.adverse (objective g) x := ⟨⟨fun i => ⟨hx.1.1 i,hx.1.2 i⟩,j,top⟩,cc,
    fun y => (deriv_eq ..).symm.trans (CubicCriticalTail.inward_zero (objective g) cop hx.1.1 cc der y),((quad_same ..).symm.trans quad).le⟩
  intro w zero; by_contra ne
  obtain ⟨v,cr⟩ := TernaryPlaneClassification.dependent_witness (objective g) cop adv ne zero
  exact no_critical g S m core v cr

theorem jet_injective (g : Input 3) (full : Full g) : Function.Injective (CubicFieldQuadraticJet.jet (objective g)) := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro q zero; by_contra nz
  let v := CubicFieldQuadraticJet.ratVec q
  have ne : v≠0 := by intro e; apply nz; funext i; have h : (q i:ℝ)=0 := congrFun e i; exact_mod_cast h
  have rad (x : V 3) : polar (objective g) castQ x v=0 := by
    rw [←CubicTwoControlCones.derivative_polar]
    have h := CubicFieldQuadraticJet.jet_value (objective g) x q
    rw [zero,map_zero] at h; exact (deriv_eq ..).trans h.symm
  obtain ⟨z,zne,k⟩ := CubicGeometricRadical.descend _ v ne rad
  obtain ⟨u,un,uk,_⟩ := CubicBoundedRadical.short_vector (objective g) ⟨z,zne,k⟩
  exact full ⟨u,un,uk⟩
end CubicTernaryContactField
