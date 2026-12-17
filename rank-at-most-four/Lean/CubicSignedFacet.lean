import CubicHyperplaneConjugacy
import CubicFacetQuadraticEscape

namespace CubicSignedFacet
open CubicPolyhedra CubicFourSearch CubicOrthantReduction OrthantRayTransfer
open CubicNegativeSecondOrder TernaryLeading CubicSecondOrder TernarySlices
open CubicScalarDifference CubicFacetQuadraticEscape RationalProjection
open Filter Topology

theorem iterated_shear (f : Objective 4) (k : Fin 4) (s : Point 4) (a : ℚ)
    (p : TernaryQuadratic.Aff 4) (data : DifferenceData f k s a p) (j : ℕ) :
    ∃ b : ℚ,∀ x : Point 4,x k=0 →
      evaluate f (x+j • s)=evaluate f x-(j:ℚ)*dot p.a (rational x)+b := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨b,ih⟩ := ih
    let w := (j+1) • s
    refine ⟨b+a*((w k:ℚ)^3-((w k:ℚ)-(s k:ℚ))^3)-p.val w,?_⟩
    intro x xk
    have diff := data.2.2 (x+w)
    have back : x+w-s=x+j • s := by change x+(j+1) • s-s=x+j • s; rw [succ_nsmul,←add_assoc,add_sub_cancel_right]
    rw [back,ih x xk] at diff
    have coord : (x+w) k=w k := by simp [xk]
    rw [coord,TernaryQuadratic.Aff.val,CubicRadicalKernel.dot_add_vec] at diff
    simp only [TernaryQuadratic.Aff.val,Nat.cast_succ]
    change evaluate f (x+w)=_
    linear_combination diff

private theorem linear_tail (u v : ℝ) (hu : 0<u) : ∀ᶠ m : ℕ in atTop,v≤(m:ℝ)*u := by
  obtain ⟨N,hN⟩ := exists_nat_gt (v/u)
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (div_le_iff₀ hu).1 (hN.le.trans (by exact_mod_cast hm))

theorem positive_coupling_slab (f : Objective 4) (k : Fin 4) (s : Point 4) (a : ℚ)
    (p : TernaryQuadratic.Aff 4) (data : DifferenceData f k s a p)
    (d : Fin 4 → ℝ) (dz : d k=0) (support : ∀ i,i≠k → 0<d i)
    (zero : form f d=0) (nq : quad f d≤0) (pos : 0<∑ i,(p.a i:ℝ)*d i) :
    ∃ t : ℤ,inSlab f (axisZ k) t t=.unbounded := by
  classical
  have nn (i) : 0≤d i := by
    by_cases eq : i=k
    · simp [eq,dz]
    · exact (support i eq).le
  obtain ⟨F,he⟩ := NegativeQuadraticRay.exists_data (poly f) (degree f)
  obtain ⟨h₃,h₂⟩ := NegativeQuadraticRay.identify_parts (poly f) (degree f) F he d
  have parts := CubicNegativeSecondOrder.parts f d
  obtain ⟨M,hM⟩ := NegativeQuadraticRay.cost_bound F nn (h₃.trans (parts.2.trans zero))
  let w (m : ℕ) := NegativeQuadraticRay.rounded F d m
  let x (m : ℕ) := intPoint (w m)
  have zeroX (m) : x m k=0 := by simp [x,w,intPoint,NegativeQuadraticRay.rounded,NegativeQuadraticRay.round,dz]
  have cost (m : ℕ) : (evaluate f (x m):ℝ)≤M+(m:ℝ)*M := by
    have h := hM m
    rw [he,lattice,h₂,parts.1] at h
    exact h.trans (le_of_sub_nonneg (by linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (m:ℝ)) nq]))
  let g := ∑ i,(p.a i:ℝ)*d i
  let R := ∑ i,|(p.a i:ℝ)|
  have near (m : ℕ) (i) : |(x m i:ℝ)-(m:ℝ)*d i|≤1 := by
    have lim := NegativeQuadraticRay.error_spec F nn m
    exact abs_le.mpr ⟨lim.1.1 i,lim.1.2 i⟩
  have row (m : ℕ) : (m:ℝ)*g-R≤(dot p.a (rational (x m)):ℝ) := by
    have bounds (i) : -|(p.a i:ℝ)|≤(p.a i:ℝ)*((x m i:ℝ)-(m:ℝ)*d i) := by
      have h := mul_le_mul_of_nonneg_left (near m i) (abs_nonneg (p.a i:ℝ))
      rw [←abs_mul,mul_one] at h; exact (abs_le.mp h).1
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bounds i)
    simp only [g,R,dot,rational,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,Finset.mul_sum]
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_neg_distrib,mul_left_comm (p.a _:ℝ) (m:ℝ)] at h
    linarith only [h]
  obtain ⟨j,hj⟩ := exists_nat_gt (M/g)
  have gap : 0<(j:ℝ)*g-M := sub_pos.mpr ((div_lt_iff₀ pos).mp hj)
  obtain ⟨b,telescope⟩ := iterated_shear f k s a p data j
  let v := j • s
  have feasible : ∀ᶠ m : ℕ in atTop,nonneg (x m+v) := by
    apply eventually_all.mpr
    intro i; by_cases eq : i=k
    · subst i; filter_upwards with m
      change 0≤x m k+(j • s) k
      rw [zeroX,zero_add,Pi.smul_apply,nsmul_eq_mul]; exact mul_nonneg (Int.natCast_nonneg _) data.1.le
    · filter_upwards [linear_tail (d i) (1-(v i:ℝ)) (support i eq)] with m large
      have low := (abs_le.mp (near m i)).1
      change 0≤x m i+v i; exact_mod_cast (show 0≤(x m i:ℝ)+(v i:ℝ) by linarith)
  refine ⟨v k,slab_of_escape f k (v k) ?_⟩
  intro B
  have high := linear_tail ((j:ℝ)*g-M) (M+(j:ℝ)*R+(b:ℝ)-(B:ℝ)+1) gap
  obtain ⟨m,feas,big⟩ := (feasible.and high).exists
  refine ⟨x m+v,feas,by simp [zeroX],?_⟩
  have eq := congrArg (fun q : ℚ => (q:ℝ)) (telescope (x m) (zeroX m))
  push_cast at eq
  have bound := mul_le_mul_of_nonneg_left (row m) (Nat.cast_nonneg (α:=ℝ) j)
  apply (Rat.cast_lt (K:=ℝ)).mp
  change (evaluate f (x m+j • s):ℝ)<(B:ℝ)
  nlinarith only [eq,bound,big,cost m]

end CubicSignedFacet
