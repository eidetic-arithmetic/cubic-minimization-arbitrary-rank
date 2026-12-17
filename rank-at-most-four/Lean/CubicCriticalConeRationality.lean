import CubicConeWeights
import CubicRegularBoundary
namespace CubicCriticalConeRationality
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicGeometricJets CubicCriticalTail CubicSecondOrder TernaryLeading CubicRationalQuadraticCone
open CubicPolyhedralSingularCone CubicConeWeights CubicRationalActiveRows CubicLexExtrema CubicPenaltyLimit
open CubicCriticalQuartic Filter
open scoped Topology BigOperators
variable {n : ℕ}

theorem quad_nonneg (f : Input (n+1)) (q : ∀ x∈box (n+1),value (part 3 f) x=0 → 0≤value (part 2 f) x)
    (x : V (n+1)) (nn : ∀ i,0≤x i) (z : form (objective f) x=0) : 0≤quad (objective f) x := by
  by_cases eq : x=0
  · subst x; rw [←CubicGeometricJets.quadratic]; exact q 0 ⟨le_rfl,zero_le_one⟩ ((leading ..).trans z)
  obtain ⟨r,pos,u,face,e⟩ := CubicRegularBoundary.normalize x nn eq
  have l : form (objective f) u=0 := by
    rw [e,form_scale] at z; exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ pos.ne')
  have v := q u ⟨fun i => (face.1 i).1,fun i => (face.1 i).2⟩ ((leading ..).trans l)
  rw [CubicGeometricJets.quadratic] at v; rw [show x=r • u from e,quad_scale]; exact mul_nonneg (sq_nonneg _) v

theorem lex_point (f : Input (n+1)) (j : Fin (n+1))
    (cop : ∀ u : V (n+1),(∀ i,0≤u i) → 0≤value (part 3 f) u)
    (q : ∀ x∈box (n+1),value (part 3 f) x=0 → 0≤value (part 2 f) x)
    (cones : rationalCones (objective f)) (x : V (n+1)) (hx : x∈locus (test f j))
    (best : Best (locus (test f j)) x) : ∃ v : Fin (n+1) → ℚ,∀ i,(v i:ℝ)=x i := by
  classical
  obtain ⟨c,g,b,top⟩ := (CubicCriticalQuartic.zero f j x (cop x hx.1.1)).mp hx.2
  have cc : copositive (objective f) := fun v nn => (leading f v) ▸ cop v nn
  rw [leading] at c; rw [CubicGeometricJets.quadratic] at b; rw [gradient] at g
  have adverse : adverse (objective f) x := ⟨⟨fun i => ⟨hx.1.1 i,hx.1.2 i⟩,j,top⟩,c,
    inward_zero _ cc hx.1.1 c g,b.le⟩
  obtain ⟨k,U,t,pos,nn,_,xt,onCone⟩ := cones x adverse
  subst x
  let A := quadMat U (objective f)
  have gt : ∀ l,grad A t l=0 := at_zero A t pos ((pull ..).symm.trans b) (fun w hp => by
    rw [←pull]; exact quad_nonneg f q _ (NN U nn _ hp) (onCone w hp).1)
  obtain ⟨v,gv,tops⟩ := active U A t gt
  let z : Weights k := fun l => v l
  let a := combine U t
  let y := combine U z
  have up : ∀ᶠ s : ℝ in 𝓝 0,∀ i,a i+s*(y i-a i)≤1 := eventually_all.mpr (fun i => upper_near _ _ (hx.1.2 i) (tops i))
  have near : ∀ᶠ s : ℝ in 𝓝 0,a+s • (y-a)∈locus (test f j) := by
    filter_upwards [positive_near t z pos,up] with s hp upper
    let w := path t z s
    have pathEq : combine U w=a+s • (y-a) := path_value U t z s
    have cube : combine U w∈box (n+1) := ⟨NN U nn w hp,fun i => (congrFun pathEq i).trans_le (upper i)⟩
    have face : combine U w j=1 := by
      rw [pathEq]; change a j+s*(y j-a j)=1
      have hj : a j=1 := top; have hj' : y j=1 := tops j top; simp [hj,hj']
    rw [←pathEq]; refine ⟨cube,(CubicCriticalQuartic.zero _ _ _ (cop _ cube.1)).mpr ?_⟩
    obtain ⟨lc,d⟩ := onCone w hp
    exact ⟨(leading ..).trans lc,(gradient ..).trans d,((CubicGeometricJets.quadratic ..).trans (pull ..)).trans (quad_path A t z gt gv s),face⟩
  have eq := line_rigid _ a (y-a) best near
  have ya := sub_eq_zero.mp eq
  refine ⟨fun i => ∑ l,(v l:ℚ)*(U l i:ℚ),fun i => ?_⟩
  have cy : ((∑ l,(v l:ℚ)*(U l i:ℚ)):ℝ)=y i := by simp [y,combine,z]
  push_cast; exact cy.trans (congrFun ya i)

end CubicCriticalConeRationality
