import CubicShortConeDirection
namespace CubicIsolatedContactHeight
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality
open CubicShiftedJets CubicCriticalQuartic CubicGeometricJets CubicCriticalTail CubicPenaltyLimit
open CubicPinnedQuartics CubicComponentHeight CubicLexRationalHeight CubicExactCriticalChart
open CubicRationalComponentHeight CubicChartWitness Metric
open scoped Polynomial
variable {n : ℕ}

theorem root (f : Input n) (r : n≤4) (j : Fin n) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (cop : ∀ u : V n,(∀ i,0≤u i) → 0≤value (part 3 f) u)
    (x : V n) (hx : x∈locus (test f j)) (radius : ℝ) (p : 0<radius)
    (only : ∀ y∈locus (test f j),y∈closedBall x radius → y=x) (i : Fin n) :
    ∃ F : Polynomial ℤ,F≠0 ∧ (∀ k,|F.coeff k|≤(2:ℤ)^denBits (2*S+8)) ∧ (F.map (Int.castRingHom ℝ)).IsRoot (x i) := by
  let q := test f j
  have nn (y : V n) (hy : y∈box n) : 0≤eval q y := by
    rw [show q=test f j from rfl,value_eq]
    linarith only [cop _ hy.1,sq_nonneg (value (part 2 f) y),sq_nonneg (value (inward f) y),sq_nonneg (y j-1)]
  obtain ⟨F,nz,b,rt⟩ := CubicQuarticPenalty.component_root (coordinate i) q (coordinate_degree _) (degree_bound f j)
    (closedBall x radius) isClosed_closedBall x ⟨hx.1,mem_closedBall_self p.le⟩ hx.2 (fun y hy => nn y hy.1)
    (fun y hy z => by rw [only y ⟨hy.1,z⟩ hy.2]; exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ p))
    (fun y hy z => by rw [only y ⟨hy.1,z⟩ hy.2])
  exact ⟨F,nz,fun k => (b k).trans (coordinate_cap _ r i _ (mass_bound f j S m)),by simpa [coordinate_eval] using rt⟩

theorem finite_root (f : Input n) (r : n≤4) (j : Fin n) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (cop : ∀ u : V n,(∀ i,0≤u i) → 0≤value (part 3 f) u)
    (finite : (locus (test f j)).Finite) (x : V n) (hx : x∈locus (test f j)) (i : Fin n) :
    ∃ F : Polynomial ℤ,F≠0 ∧ (∀ k,|F.coeff k|≤(2:ℤ)^denBits (2*S+8)) ∧ (F.map (Int.castRingHom ℝ)).IsRoot (x i) := by
  letI := finite.fintype
  obtain ⟨r₀,pos,eq⟩ := Metric.exists_closedBall_inter_eq_singleton_of_discrete hx
  exact root f r j S m cop x hx r₀ pos (fun y hy hb => by
    have h : y∈({x} : Set (V n)) := eq ▸ (show y∈closedBall x r₀ ∩ locus (test f j) from ⟨hb,hy⟩)
    exact Set.mem_singleton_iff.mp h) i

theorem short (f : Input (n+1)) (r : n+1≤4) (j : Fin (n+1)) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (cop : ∀ u : V (n+1),(∀ i,0≤u i) → 0≤value (part 3 f) u)
    (finite : (locus (test f j)).Finite) (x : V (n+1)) (hx : x∈locus (test f j))
    (v : Fin (n+1) → ℚ) (eq : ∀ i,(v i:ℝ)=x i) : ShortDirection f (CubicShortConeDirection.multiplier*(S+1)) := by
  let B := denBits (2*S+8)
  have bd (i) : (v i).den≤2^B := by
    obtain ⟨F,ne,b,rt⟩ := finite_root f r j S m cop finite x hx i
    rw [←eq i] at rt
    exact_mod_cast denominator_bound F ne _ b (v i) rt
  obtain ⟨z,d,p,_,rep,sz⟩ := simultaneous v x eq hx.1 _ bd
  obtain ⟨c,g,b,top⟩ := (CubicCriticalQuartic.zero _ _ _ (cop x hx.1.1)).mp hx.2
  have cr := scaled_critical f x ⟨hx.1,j,top⟩ c g b.le z d (by exact_mod_cast p) (funext rep)
  refine ⟨z,cr.1,cr.2.1,fun l => ?_,CubicConcaveDirection.critical_concave f (fun y nn => (leading f y) ▸ cop y nn) z cr⟩
  have h : |z l|≤((2:ℤ)^B)^(n+1) := by simpa using sz l
  rw [←pow_mul] at h
  apply h.trans (pow_le_pow_right₀ (by decide) _)
  have rr := Nat.mul_le_mul_left B r
  have le : B*4≤CubicShortConeDirection.multiplier*(S+1) := by
    simp [B,denBits,CubicShortConeDirection.multiplier,growth]; omega
  exact rr.trans le

end CubicIsolatedContactHeight
