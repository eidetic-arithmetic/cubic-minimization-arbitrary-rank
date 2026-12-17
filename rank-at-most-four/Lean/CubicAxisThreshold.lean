import CubicConcaveDirection
import CubicRawRayWitness

namespace CubicAxisThreshold
open CubicPolyhedra CubicIntegerJets CubicOrthantReduction CubicConcaveDirection CubicQuadraticThreshold
open CubicRawRayWitness IntegerLineOptimizer CubicCompactInequality

theorem hit_eval {n} (f : Input n) (x : Point n) : Hit f x ↔ TernarySlices.nonneg x ∧ evalZ f x≤0 := by
  unfold Hit; rw [CubicIntegerDifference.eval_int]; norm_cast

theorem small_point (f : Input 1) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (x : Point 1) (h : Hit f x) : ∃ y,Hit f y ∧ boundedPoint (S+13) y := by
  let v : Point 1 := 1
  let z := fun k : ℤ => evalZ f (line 0 v k)
  let p := onLine (objective f) 0 v
  have ev (i) : (z i:ℚ)=p.eval i := (correct_eval ..).trans (restrict_eval ..).symm
  have ip := interpolation p z ev
  let k := (x 0).toNat
  have eq : line 0 v (k:ℤ)=x := by
    funext i; have e : i=0 := Subsingleton.elim _ _; subst i
    simpa [line,v,k] using Int.toNat_of_nonneg (h.1 0)
  have low : (interpolate z).eval k≤0 := by
    rw [ip]; have j := ((hit_eval ..).mp h).2; change 6*evalZ f (line 0 v (k:ℤ))≤0; rw [eq]; omega
  obtain ⟨j,js,jh⟩ := hit_early _ k low
  have score (i : Fin 4) : |z i.val|≤(2:ℤ)^6*2^S := by
    have b (l) : |line 0 v i.val l|≤(2:ℤ)^2 := by
      simp [line,v]
    exact (eval_bound f _ 2 b).trans (mul_le_mul_of_nonneg_left m (by decide))
  have cut := cut_height z _ score
  have jz : (j:ℤ)≤stop (interpolate z) := by exact_mod_cast js
  have cap : (j:ℤ)≤(2:ℤ)^(S+13) := by
    rw [pow_add]; norm_num at cut ⊢; have a := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=S); omega
  refine ⟨line 0 v j,(hit_eval ..).mpr ⟨fun i => ?_,?_⟩,?_⟩
  · exact (show 0≤line 0 v j i by simp [line,v])
  · rw [ip] at jh; change evalZ f (line 0 v j)≤0; change 6*evalZ f (line 0 v j)≤0 at jh; omega
  · intro i; simpa [line,v] using cap

end CubicAxisThreshold
