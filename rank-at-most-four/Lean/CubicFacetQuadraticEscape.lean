import CubicFourSearch

/-! The sign-directed rounding used for a negative quadratic term preserves
every coordinate that is zero along the real recession ray. -/
namespace CubicFacetQuadraticEscape
open CubicPolyhedra CubicFourSearch CubicOrthantReduction OrthantRayTransfer
open CubicNegativeSecondOrder TernaryLeading CubicSecondOrder TernarySlices
open IntegerLineOptimizer OneRecessionDirection RationalProjection CubicFiberReduction

theorem supported_escape {n : ℕ} (f : Objective (n+1)) (d : Fin (n+1) → ℝ)
    (nn : ∀ i,0≤d i) (zero : form f d=0) (negative : quad f d<0) :
    ∀ B : ℚ,∃ x : Point (n+1),nonneg x ∧ (∀ i,d i=0 → x i=0) ∧ evaluate f x<B := by
  obtain ⟨F,he⟩ := NegativeQuadraticRay.exists_data (poly f) (degree f)
  obtain ⟨h₃,h₂⟩ := NegativeQuadraticRay.identify_parts (poly f) (degree f) F he d
  have parts := CubicNegativeSecondOrder.parts f d
  have path := (NegativeQuadraticRay.negative_quadratic_direction F nn
    (h₃.trans (parts.2.trans zero)) (h₂.trans_lt (parts.1.trans_lt negative))).1
  intro B
  obtain ⟨m,hm⟩ := (path.eventually_lt_atBot (B:ℝ)).exists
  let w := NegativeQuadraticRay.rounded F d m
  refine ⟨intPoint w,fun i => Int.natCast_nonneg _,?_,?_⟩
  · intro i hi
    simp [intPoint,w,NegativeQuadraticRay.rounded,NegativeQuadraticRay.round,hi]
  · rw [he,lattice] at hm
    exact_mod_cast hm

attribute [local irreducible] RankThreeMinimum.solve RankThreeMinimum.localSolve

theorem slab_of_escape (f : Objective 4) (k : Fin 4) (t : ℤ)
    (escape : ∀ B : ℚ,∃ x : Point 4,nonneg x ∧ x k=t ∧ evaluate f x<B) :
    inSlab f (axisZ k) t t=.unbounded := by
  have ax : rational (axisZ k)=OneRecessionDirection.axis k := by
    ext i; simp [rational,axisZ,OneRecessionDirection.axis,apply_ite Int.cast]
  have nz : rational (axisZ k)≠0 := by
    intro h; have eq := congrFun h k; simp [axisZ,rational] at eq
  let A := slab (rational (axisZ k)) (t:ℚ) t (orthant 4)
  have inDomain (B : ℚ) : ∃ x : Point 4,inPoly A (rational x) ∧ evaluate f x<B := by
    obtain ⟨x,xn,support,lt⟩ := escape B
    refine ⟨x,(slab_spec ..).2 ⟨?_,(orthant_spec ..).2 xn⟩,lt⟩
    rw [ax,axis_eval]; simp [rational,support]
  have drop := slab_drop (rational (axisZ k)) nz (t:ℚ) t (orthant 4)
  have ok := RankThreeMinimum.solve_correct f A (by dsimp only [A]; omega)
  change Correct (evaluate f) (fun x => inPoly A (rational x)) (inSlab f (axisZ k) t t) at ok
  cases eq : inSlab f (axisZ k) t t with
  | empty => rw [eq] at ok; obtain ⟨x,hx,_⟩ := inDomain 0; exact (ok x hx).elim
  | minimum y =>
    rw [eq] at ok; obtain ⟨x,hx,lt⟩ := inDomain (evaluate f y)
    exact ((not_lt_of_ge (ok.2 x hx)) lt).elim
  | unbounded => rfl

theorem coordinate_slab (f : Objective 4) (d : Fin 4 → ℝ) (k : Fin 4) (dz : d k=0)
    (nn : ∀ i,0≤d i) (zero : form f d=0) (negative : quad f d<0) :
    inSlab f (axisZ k) 0 0=.unbounded := by
  apply slab_of_escape
  intro B; obtain ⟨x,hn,hz,lt⟩ := supported_escape f d nn zero negative B
  exact ⟨x,hn,hz k dz,lt⟩

theorem geometry (f : Objective 4) (d : Fin 4 → ℝ) (k : Fin 4) (dz : d k=0)
    (nn : ∀ i,0≤d i) (zero : form f d=0) (negative : quad f d<0) : Geometry f := by
  apply slab_geometry f (axisZ k) 0 0 _ (coordinate_slab f d k dz nn zero negative)
  intro h; have eq := congrFun h k; simp [axisZ,rational] at eq

end CubicFacetQuadraticEscape
