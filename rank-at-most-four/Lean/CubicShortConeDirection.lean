import CubicCriticalConeRationality
import CubicCriticalSupport
import CubicTwoControlCones
import CubicLinearFactor
namespace CubicShortConeDirection
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicGeometricJets CubicCriticalTail CubicChartWitness CubicRationalComponentHeight CubicPenaltyLimit
open CubicLexRationalHeight CubicCriticalQuartic CubicExactCriticalChart CubicPolyhedralSingularCone
variable {n : ℕ}

def multiplier := 36*(growth+1)^4

theorem bit_bound (n S : ℕ) (r : n≤4) : level n (2*S+8)*n ≤ multiplier*(S+1) := by
  have a := Nat.pow_le_pow_right (by omega : 0<growth+1) r
  have z := Nat.mul_le_mul (Nat.mul_le_mul a (by omega : 2*S+8+1≤9*(S+1))) r
  exact z.trans_eq (by unfold multiplier; ring)

theorem short (f : Input (n+1)) (r : n+1≤4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (cop : ∀ u : V (n+1),(∀ i,0≤u i) → 0≤value (part 3 f) u)
    (q : ∀ u∈box (n+1),value (part 3 f) u=0 → 0≤value (part 2 f) u)
    (cones : rationalCones (objective f)) (j : Fin (n+1)) (ne : (locus (test f j)).Nonempty) :
    ShortDirection f (multiplier*(S+1)) := by
  obtain ⟨x,hx,best⟩ := CubicLexExtrema.exists_best _ (compact_locus _) ne
  obtain ⟨v,e⟩ := CubicCriticalConeRationality.lex_point f j cop q cones x hx best
  have nn (x : V (n+1)) (h : x∈box _) : 0≤eval (test f j) x := by
    rw [value_eq]; linarith only [cop x h.1,sq_nonneg (value (part 2 f) x),sq_nonneg (value (inward f) x),sq_nonneg (x j-1)]
  let B := level (n+1) (2*S+8)
  have den := denominators (test f j) r (degree_bound f j) _ (mass_bound f j S m) nn x hx.1 hx.2
    (fun i y hy z => best i y ⟨hy,z⟩) v e
  have bound (i) : (v i).den≤2^B := by exact_mod_cast den i
  obtain ⟨z,d,p,_,eq,sz⟩ := simultaneous v x e hx.1 _ bound
  obtain ⟨c,g,b,top⟩ := (CubicCriticalQuartic.zero _ _ _ (cop x hx.1.1)).mp hx.2
  have cr := scaled_critical f x ⟨hx.1,j,top⟩ c g b.le z d (by exact_mod_cast p) (funext eq)
  refine ⟨z,cr.1,cr.2.1,fun l => ?_,CubicConcaveDirection.critical_concave f (fun y nn => (leading f y) ▸ cop y nn) z cr⟩
  have h : |z l|≤((2:ℤ)^B)^(n+1) := by simpa using sz l
  rw [←pow_mul] at h
  exact h.trans (pow_le_pow_right₀ (by decide) (bit_bound _ _ r))

theorem excluded (f : Input (n+1)) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (e : Exceptional f (multiplier*(S+1))) : ¬rationalCones (objective f) := by
  rintro cones
  obtain ⟨r,_,_,absent,cop,q,x,sh,c,g,b⟩ := e
  obtain ⟨j,top⟩ := sh.2
  exact absent (short f r.2 S m cop q cones j ⟨x,sh.1,(CubicCriticalQuartic.zero _ _ _ (cop x sh.1.1)).mpr ⟨c,g,b,top⟩⟩)

theorem irreducible (f : Input (n+1)) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (e : Exceptional f (multiplier*(S+1))) : Irreducible (CubicSingularJoins.leading (objective f) : MvPolynomial (Fin (n+1)) ℚ) := by
  by_contra red
  obtain ⟨a,G,shape,sym⟩ := CubicLinearFactor.reducible_shape _ red
  have cc : CubicSecondOrder.copositive (objective f) := fun y nn => (leading f y) ▸ e.2.2.2.2.1 y nn
  exact excluded f S m e (CubicLinearFactor.rational_cones shape sym cc)

theorem no_singular_plane (f : Input 4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (e : Exceptional f (multiplier*(S+1))) (irr : Irreducible (CubicSingularJoins.leading (objective f) : MvPolynomial (Fin 4) ℂ)) :
    CubicSurfaceNodes.NoSingularPlane (objective f) ℂ := by
  by_contra plane
  exact excluded f S m e (CubicTwoControlCones.singular_plane _ irr plane)

end CubicShortConeDirection
