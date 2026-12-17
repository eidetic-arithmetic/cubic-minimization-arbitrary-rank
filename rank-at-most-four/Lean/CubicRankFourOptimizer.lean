import CubicClippedFacet
import CubicSignedFacet

/-! Unconditional exact minimization on a rational polyhedron of recession
rank at most four, in arbitrary ambient dimension. -/
namespace CubicRankFourOptimizer
open CubicPolyhedra TernaryLeading CubicSingularJoins CubicSurfaceNodes
open CubicFourSearch CubicScalarNormFacet CubicFourBoundaryLocus CubicScalarDifference
open CubicCriticalTail CubicSecondOrder CubicTwoControlCones TernarySlices
open CubicBoundaryEscape CubicSurfaceField RationalProjection IntegerLineOptimizer

attribute [local irreducible] CubicBoundedRadical.four RankThreeMinimum.solve inSlab

theorem final_facet (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ))
    (no : CubicBoundedRadical.four f=none) :
    Geometry f ∨ ∃ p z,CubicClippedFacet.trial f p=some z := by
  classical
  by_cases done : Geometry f
  · exact Or.inl done
  have cop : copositive f := by by_contra h; exact done (fun hc => (h hc).elim)
  have iso : NoSingularPlane f ℂ := by by_contra h; exact done (plane_geometry f irr h)
  obtain ⟨d,nf,k,v,a,dz,deg,ind,hd,sg,vk,ap,shape⟩ :=
    (geometry_or_facet_split f irr no).resolve_left done
  letI := nf
  have supp (i) (ne : i≠k) : 0<d i := lt_of_le_of_ne (hd.1 i).1
    (Ne.symm ((facet_envelope d deg ind k dz).2 i ne))
  obtain ⟨j,one⟩ := hd.2
  have unique := unique_of_semidefinite f j d one sg (facet_curvature f cop d sg k dz supp) irr iso
  obtain ⟨s,p,data⟩ := extract_at f k v a vk ap shape
  have c0 : form f d=0 := (same_form ..).trans (value_at_singular f d sg)
  by_cases posQ : 0<quad f d
  · left; apply monotone_geometry _ _ (split_sign f k v a vk ap shape)
    rintro ⟨y,hy⟩
    have sy : singular f y := fun w => (derivative_polar ..).symm.trans (hy.2.2.1 w)
    have eq := unique y sy
    have nz : y j≠0 := by
      intro zero; have yn : y=0 := by simpa [zero] using eq
      obtain ⟨i,atI⟩ := hy.1.2; rw [yn] at atI; exact zero_ne_one atI
    have neg := hy.2.2.2
    rw [eq,quad_scale] at neg
    exact ((not_lt_of_ge neg) (mul_pos (sq_pos_of_ne_zero nz) posQ)).elim
  by_cases pz : (∑ i,(p.a i:ℝ)*d i)=0
  · exact Or.inl (zero_slope_geometry f k s a p data d dz deg ind pz)
  rcases lt_or_gt_of_ne pz with down|up
  · right
    apply CubicClippedFacet.cut_complete f p.a s k data.1 (3*a*(s k:ℚ))
      (-3*a*(s k:ℚ)^2) (a*(s k:ℚ)^3-p.b)
    · have sk := data.1; positivity
    · intro x h
      rw [data.2.2,TernaryQuadratic.Aff.val]
      linarith only [h,show a*((x k:ℚ)^3-((x k:ℚ)-(s k:ℚ))^3)=
        3*a*(s k:ℚ)*(x k:ℚ)^2+(-3*a*(s k:ℚ)^2)*(x k:ℚ)+a*(s k:ℚ)^3 by ring]
    · intro y recession nz sy
      obtain ⟨bound,nn⟩ := CubicClippedFacet.recession_spec p.a y recession
      have eq := unique y sy
      have t : 0<y j := lt_of_le_of_ne (nn j) (by intro z; apply nz; simpa [←z] using eq)
      have rep (i) : y i=y j*d i := congrFun eq i
      have row : ∑ i,(p.a i:ℝ)*y i=y j*(∑ i,(p.a i:ℝ)*d i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [rep i]; ring
      exact (not_lt_of_ge bound) (row.trans_lt (mul_neg_of_pos_of_neg t down))
  · obtain ⟨t,eq⟩ := CubicSignedFacet.positive_coupling_slab f k s a p data d dz supp c0 (le_of_not_gt posQ) up
    left; apply slab_geometry f (axisZ k) t t _ eq
    intro h; have z := congrFun h k; simp [axisZ,rational] at z

abbrev Candidate := ℕ ⊕ CubicClippedFacet.Plan
def test (f : Objective 4) : Candidate → Option (Answer (Point 4))
  | .inl fuel => searchFour f fuel
  | .inr p => CubicClippedFacet.trial f p

theorem accepts (f : Objective 4) : ∃ w,(test f w).isSome=true := by
  classical
  have basic (h : CubicBoundedRadical.four f=none → Geometry f) : ∃ w,(test f w).isSome=true := by
    obtain ⟨N,hN⟩ := search_complete f h
    obtain ⟨a,ok⟩ := hN N le_rfl
    exact ⟨.inl N,by simp [test,ok]⟩
  by_cases no : CubicBoundedRadical.four f=none
  · rcases CubicHyperplaneConjugacy.cell_alternatives f no with done|⟨irr,_⟩
    · exact basic (fun _ => done)
    rcases final_facet f irr no with done|⟨p,z,ok⟩
    · exact basic (fun _ => done)
    · exact ⟨.inr p,by simp [test,ok]⟩
  · exact basic (fun h => (no h).elim)

def solveCell (f : Objective 4) : Answer (Point 4) :=
  (test f (Encodable.choose (accepts f))).get (Encodable.choose_spec (accepts f))

attribute [local irreducible] searchFour CubicClippedFacet.trial

theorem test_sound (f : Objective 4) (z : Candidate) (a : Answer (Point 4)) (eq : test f z=some a) :
    Correct (evaluate f) nonneg a := by
  cases z with
  | inl n => exact search_sound f n a eq
  | inr p => exact CubicClippedFacet.trial_sound f p a eq

attribute [local irreducible] test

theorem solveCell_correct (f : Objective 4) : Correct (evaluate f) nonneg (solveCell f) := by
  let w : Candidate := Encodable.choose (accepts f)
  have h : test f w=some (solveCell f) := (Option.some_get (Encodable.choose_spec (accepts f))).symm
  apply test_sound f w (solveCell f) h

attribute [local irreducible] solveCell RankThreeMinimum.localSolve
open CubicOrthantReduction EndToEndManuscriptVerification in
def localRun (k : ℕ) (f : Objective k) : Answer (Fin k → ℕ) := by
  by_cases e : k=4
  · subst k; exact transport TernaryQuadratic.toNatPoint (solveCell f)
  · exact RankThreeMinimum.localSolve k f

open CubicOrthantReduction in
theorem local_correct (k : ℕ) (hk : k≤4) (f : Objective k) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (localRun k f) := by
  by_cases e : k=4
  · subst k; simp only [localRun,dif_pos rfl]; exact TernaryQuadratic.toNat_correct _ (solveCell_correct _)
  · simp only [localRun,dif_neg e]; exact RankThreeMinimum.local_correct _ _ (by omega)

open EndToEndManuscriptVerification
def solveRankFour {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cs : PolyCoeffs n) : Answer (Point n) :=
  CubicOrthantReduction.solve localRun (coeffsToObjective cs) (matrixInequalities A b)

theorem solveRankFour_correct {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (cs : PolyCoeffs n)
    (hr : recessionRank A ≤ 4) (hcs : ValidCubicCoeffs cs) :
    match solveRankFour A b cs with
    | .empty => ∀ x : Fin n → ℤ, realPoint x ∉ realPolyhedron A b
    | .unbounded => ∀ B : ℝ, ∃ x : Fin n → ℤ,
        realPoint x ∈ realPolyhedron A b ∧ evalIntReal (coeffsToMvPolynomial cs) x < B
    | .minimum xStar =>
        realPoint xStar ∈ realPolyhedron A b ∧
        ∀ y : Fin n → ℤ, realPoint y ∈ realPolyhedron A b →
          evalIntReal (coeffsToMvPolynomial cs) xStar ≤
            evalIntReal (coeffsToMvPolynomial cs) y := by
  have hr' : OneRecessionDirection.rank (matrixInequalities A b) ≤ 4 :=
    (recessionRank_eq_rank A b).symm.trans_le hr
  have hcorr := CubicOrthantReduction.solve_correct localRun local_correct (coeffsToObjective cs) (matrixInequalities A b) hr'
  unfold solveRankFour
  cases hs : CubicOrthantReduction.solve localRun (coeffsToObjective cs) (matrixInequalities A b) with
  | empty =>
    rw [hs] at hcorr
    intro x hx
    exact hcorr x ((lattice_mem_iff_inPoly A b x).mp hx)
  | unbounded =>
    rw [hs] at hcorr
    intro B
    obtain ⟨k, hk⟩ := exists_nat_gt (-B)
    let qBound : ℚ := -(k : ℚ)
    have hBk : (qBound : ℝ) < B := by
      dsimp [qBound]; push_cast; linarith
    obtain ⟨x, hx, hval⟩ := hcorr qBound
    refine ⟨x, (lattice_mem_iff_inPoly A b x).mpr hx, ?_⟩
    rw [evalIntReal_eq_cast, ← coeffsToObjective_eval cs hcs x]
    exact (Rat.cast_lt.mpr hval).trans hBk
  | minimum xStar =>
    rw [hs] at hcorr
    refine ⟨(lattice_mem_iff_inPoly A b xStar).mpr hcorr.1, fun y hy => ?_⟩
    rw [evalIntReal_eq_cast, evalIntReal_eq_cast,
      ← coeffsToObjective_eval cs hcs xStar, ← coeffsToObjective_eval cs hcs y]
    exact_mod_cast hcorr.2 y ((lattice_mem_iff_inPoly A b y).mp hy)


end CubicRankFourOptimizer
