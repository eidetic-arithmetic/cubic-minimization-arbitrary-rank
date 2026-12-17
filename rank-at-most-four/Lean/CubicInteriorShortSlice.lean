import CubicSmallFieldNormal
import CubicOrdinarySlabHeight
namespace CubicInteriorShortSlice
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicGeometricJets CubicCriticalTail CubicCriticalQuartic CubicPenaltyLimit CubicExactCriticalChart
open CubicSurfaceField CubicSurfaceClassification CubicRationalEnvelope CubicSurfaceNodes CubicSingularJoins
open CubicSecondOrder TernaryLeading CubicOrdinarySlabHeight RationalProjection TernarySlices CubicQuadraticThreshold
open Filter
open scoped Topology BigOperators

def rowBits (S : ℕ) := CubicSmallFieldNormal.width (CubicPinnedQuartics.denBits (2*S+8))
def sliceBits (S : ℕ) := rowBits S+widthBits S+2
theorem linear (S : ℕ) : sliceBits S≤sliceBits 1*(S+1) := by
  simp only [sliceBits,rowBits,CubicSmallFieldNormal.width,CubicPinnedQuartics.denBits,widthBits]
  ring_nf; omega

theorem tube_level (f : Input 4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (d : V 4) (a : Point 4) (ad : ∑ i,(a i:ℝ)*d i=0) (sz : ∀ i,|a i|≤(2:ℤ)^rowBits S)
    (y : Point 4) (close : CubicBoundaryComparison.close d (slabWidth f) y) :
    |CubicShortKernel.pair a y|≤(2:ℤ)^sliceBits S := by
  obtain ⟨t,range⟩ := close
  have e : ((CubicShortKernel.pair a y:ℤ):ℝ)=∑ i,(a i:ℝ)*((y i:ℝ)-t*d i) := by
    have z : ∑ i,(a i:ℝ)*(t*d i)=0 := by simpa [Finset.mul_sum,mul_left_comm] using congrArg (t*·) ad
    simp [CubicShortKernel.pair,mul_sub,Finset.sum_sub_distrib,z]
  have h (i) : |(a i:ℝ)*((y i:ℝ)-t*d i)|≤(2:ℝ)^rowBits S*(2:ℝ)^widthBits S := by
    rw [abs_mul]; exact mul_le_mul (by exact_mod_cast sz i) ((range i).trans (by exact_mod_cast width_bits f S m)) (abs_nonneg _) (by positivity)
  have v := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum (fun i _ => h i))
  rw [←e] at v; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  have bound : |((CubicShortKernel.pair a y:ℤ):ℝ)|≤(2:ℝ)^sliceBits S := by
    rw [sliceBits,pow_add,pow_add]; norm_num at v ⊢; linarith only [v]
  exact_mod_cast bound

/-- A single small row and level select an occupied slice of rank at most three.
The parameter realizing the occupancy can still be large. -/
theorem slice (f : Input 4) (j : Fin 4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (ex : Exceptional f (CubicShortConeDirection.multiplier*(S+1)))
    (irr : Irreducible (CubicSingularJoins.leading (objective f) : Poly 4 ℂ))
    (d : V 4) (hd : d∈locus (test f j)) (inside : ∀ i,0<d i) (x : Point 4) (nn : nonneg x) :
    ∃ (a : Point 4) (h : ℤ) (y : Point 4),a≠0 ∧ (∀ i,|a i|≤(2:ℤ)^rowBits S) ∧ |h|≤(2:ℤ)^sliceBits S ∧
      OneRecessionDirection.rank (slab (rational a) h h (orthant 4))≤3 ∧
      inPoly (slab (rational a) h h (orthant 4)) (rational y) ∧ evaluate (objective f) y≤evaluate (objective f) x := by
  classical
  have cop := ex.2.2.2.2.1
  have cc : copositive (objective f) := fun y nn => (CubicGeometricJets.leading f y) ▸ cop y nn
  obtain ⟨⟨nf,deg,_,ind⟩,roots⟩ := CubicQuaternaryContactField.field f j S m ex irr d hd
  letI := nf
  obtain ⟨a,ne,env,size⟩ := CubicSmallFieldNormal.envelope d _ deg ind roots
  let φ : coordField d →+* ℂ := Complex.ofRealHom.comp (algebraMap _ ℝ)
  have mem : φ ∘ coord d∈conjugateSpan d := Submodule.subset_span ⟨φ,rfl⟩
  rw [env] at mem
  have ad : ∑ i,(a i:ℝ)*d i=0 := by
    apply Complex.ofReal_injective; push_cast
    exact mem
  obtain ⟨sg,one⟩ := CubicQuaternaryContactField.singular_at f j cc d hd
  have h := (CubicCriticalQuartic.zero _ _ _ (cop d hd.1.1)).mp hd.2
  have cz : cubic (objective f) castQ d=0 := by rw [←CubicBoundaryEscape.same_form,←CubicGeometricJets.leading]; exact h.1
  have near : ∀ᶠ u in 𝓝 d,∀ i,0<u i := eventually_all.mpr (fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (inside i)))
  have loc : ∀ᶠ u in 𝓝 d,0≤cubic (objective f) castQ u := by
    filter_upwards [near] with u good; rw [←CubicBoundaryEscape.same_form]; exact cc _ fun i => (good i).le
  obtain ⟨_,_,_,_,ord⟩ := isolated_field (objective f) j d one cz loc irr (CubicShortConeDirection.no_singular_plane f S m ex irr)
  obtain ⟨y,hy,cost,alt⟩ := tube f d hd.1 j one sg (fun u nn => (cc u nn).trans_eq (CubicBoundaryEscape.same_form (objective f) u)) ord x nn
  have output (v : Point 4) (nz : v≠0) (size : ∀ i,|v i|≤(2:ℤ)^rowBits S) (bound : |CubicShortKernel.pair v y|≤(2:ℤ)^sliceBits S) :
      ∃ (a : Point 4) (h : ℤ) (y : Point 4),a≠0 ∧ (∀ i,|a i|≤(2:ℤ)^rowBits S) ∧ |h|≤(2:ℤ)^sliceBits S ∧
      OneRecessionDirection.rank (slab (rational a) h h (orthant 4))≤3 ∧
      inPoly (slab (rational a) h h (orthant 4)) (rational y) ∧ evaluate (objective f) y≤evaluate (objective f) x := by
    have rz : rational v≠0 := by intro e; apply nz; funext i; have hz : (v i:ℚ)=0 := congrFun e i; exact_mod_cast hz
    have rank := CubicFiberReduction.slab_drop (rational v) rz (CubicShortKernel.pair v y) (CubicShortKernel.pair v y) (orthant 4)
    have eq : dot (rational v) (rational y)=(CubicShortKernel.pair v y:ℚ) := by simp [dot,rational,CubicShortKernel.pair]
    exact ⟨v,_,y,nz,size,bound,by omega,(slab_spec ..).mpr ⟨⟨eq.ge,eq.le⟩,(orthant_spec _).mpr hy⟩,cost⟩
  rcases alt with ⟨i,sm⟩|close
  · apply output (axisZ i) (by intro e; have eq := congrFun e i; simp [axisZ] at eq) (fun l => by
      by_cases h : l=i <;> simp [axisZ,h,one_le_pow₀ (by decide : (1:ℤ)≤2)])
    have wd : (widthBits S)≤sliceBits S := by unfold sliceBits; omega
    simp only [CubicShortKernel.pair,axisZ,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,abs_of_nonneg (hy i)]
    exact sm.trans ((by exact_mod_cast width_bits f S m : (slabWidth f:ℤ)≤(2:ℤ)^widthBits S).trans (pow_le_pow_right₀ (by decide) wd))
  · exact output a ne size (tube_level f S m d a ad size y close)
end CubicInteriorShortSlice
