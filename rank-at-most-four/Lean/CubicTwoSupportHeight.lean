import CubicFlatBoundaryProfile

namespace CubicTwoSupportHeight
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicQuadraticLift CubicChartWitness CubicBinaryFace CubicGeometricJets CubicBinaryCriticalHeight
open CubicCriticalTail CubicExactCriticalChart
variable {n : ℕ}

def width (S : ℕ) := rayBits (S+4)

theorem on_face (f : Input (n+1)) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (cop : ∀ u : V (n+1),(∀ i,0≤u i) → 0≤value (part 3 f) u)
    (q : ∀ u∈box (n+1),value (part 3 f) u=0 → 0≤value (part 2 f) u)
    (s : Fin (n+1) → Option (Fin 2)) (x : V 2) (X : Shell x) (E : Shell (embed s x))
    (z : value (part 3 f) (embed s x)=0) (grad : value (inward f) (embed s x)=0)
    (low : value (part 2 f) (embed s x)=0) : ∃ v : Point (n+1),CubicCriticalTail.critical (objective f) v ∧
      ∀ i,|v i|≤(2:ℤ)^width S := by
  let g := restrict s f
  have obtainCrit (v : Point 2) (r : ℝ) (hr : 0<r) (eq : castPoint v=fun i => r*x i) (sz : ∀ i,|v i|≤(2:ℤ)^width S) :
      ∃ v : Point (n+1),CubicCriticalTail.critical (objective f) v ∧ ∀ i,|v i|≤(2:ℤ)^width S := by
    have E' := funext (scale_cast s v x r (fun j => congrFun eq j))
    exact ⟨embed s v,scaled_critical f _ E z grad low.le _ r hr E',size s v _ sz⟩
  by_cases nz : BinaryCriticalRays.Nonzero (CubicBinaryProfile.profile g)
  · have co (y : V 2) (nn : ∀ i,0≤y i) : 0≤value (part 3 g) y := by
      rw [parts_value]; exact cop _ (fun i => by cases e : s i <;> simp [embed,e,nn])
    obtain ⟨v,r,pr,eq,sz⟩ := direction g S ((CubicBinaryFace.mass s f).trans m) nz co x X ((parts_value ..).trans z)
    exact obtainCrit v r pr eq (fun i => (sz i).trans (pow_le_pow_right₀ (by decide) (by unfold width rayBits; omega)))
  have zero (y : V 2) : value (part 3 f) (embed s y)=0 := by
    rw [←parts_value,CubicBinaryProfile.form_eq]; exact CubicBinaryProfile.zero_form _ nz ..
  let a := CubicFlatBoundaryProfile.test s f
  by_cases active : BinaryCriticalRays.Nonzero (CubicBinaryProfile.profile a)
  · have van : value (part 3 a) x=0 := by rw [CubicFlatBoundaryProfile.identity,grad,low]; ring
    obtain ⟨v,r,pr,eq,sz⟩ := direction a (S+4) (CubicFlatBoundaryProfile.mass_bound s f S m) active
      (CubicFlatBoundaryProfile.nonnegative s f zero cop q) x X van
    exact obtainCrit v r pr eq sz
  · obtain ⟨gr,qu⟩ := CubicFlatBoundaryProfile.ones_zero s f zero cop q active
    let v : Point (n+1) := embed s (1 : Point 2)
    have e : castPoint v=fun i => (1:ℝ)*embed s (1:V 2) i := funext (scale_cast s _ _ 1 (fun i => by simp))
    have sh : Shell (embed s (1:V 2)) := by
      refine ⟨cube s _ (by constructor <;> intro i <;> simp),?_⟩
      obtain ⟨j,one⟩ := E.2
      use j; cases h : s j <;> simp [embed,h] at one ⊢
    have ht : ∀ i,|(1:Point 2) i|≤(2:ℤ)^width S := fun _ => by simp [one_le_pow₀ (by decide : (1:ℤ)≤2)]
    exact ⟨v,scaled_critical f _ sh (zero _) gr qu.le v 1 zero_lt_one e,size s _ _ ht⟩

theorem pair (f : Input (n+1)) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (cop : ∀ u : V (n+1),(∀ i,0≤u i) → 0≤value (part 3 f) u)
    (q : ∀ u∈box (n+1),value (part 3 f) u=0 → 0≤value (part 2 f) u) (x : V (n+1)) (sh : Shell x)
    (z : value (part 3 f) x=0) (grad : value (inward f) x=0) (low : value (part 2 f) x=0)
    (i j : Fin (n+1)) (supp : ∀ k,k≠i → k≠j → x k=0) :
    ShortDirection f (width S) := by
  let s := fun k => if k=i then some (0:Fin 2) else if k=j then some 1 else none
  let u : V 2 := ![x i,x j]
  have eq : embed s u=x := by
    funext k; by_cases a : k=i
    · subst k; simp [embed,s,u]
    by_cases b : k=j
    · subst k; simp [embed,s,u,a]
    · simp [embed,s,u,a,b,supp k a b] 
  have boxU : u∈box 2 := by
    constructor <;> intro k <;> fin_cases k <;> first | exact sh.1.1 _ | exact sh.1.2 _
  obtain ⟨l,one⟩ := sh.2
  have us : Shell u := by
    refine ⟨boxU,?_⟩
    by_cases a : l=i
    · exact ⟨0,by change x i=1; rwa [a] at one⟩
    by_cases b : l=j
    · exact ⟨1,by change x j=1; rwa [b] at one⟩
    rw [supp l a b] at one; norm_num at one
  obtain ⟨v,c,sz⟩ := on_face f S m cop q s u us (eq ▸ sh) (eq ▸ z) (eq ▸ grad) (eq ▸ low)
  have co : CubicSecondOrder.copositive (objective f) := fun y nn => (leading f y) ▸ cop y nn
  exact ⟨v,c.1,c.2.1,sz,CubicConcaveDirection.critical_concave f co v c⟩

end CubicTwoSupportHeight
