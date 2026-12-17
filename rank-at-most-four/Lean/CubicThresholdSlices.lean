import CubicGeometricJets

namespace CubicThresholdSlices
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicChartWitness CubicTranslatedSublevel CubicQuadraticThreshold CubicRawSingularThreshold
variable {n : ℕ}

def Step (f : Input n) (B : ℕ) : Prop := ∃ z,Hit f z ∧ (boundedPoint B z ∨ ∃ j,z j≤(2:ℤ)^B)

theorem widen (f : Input n) {b B : ℕ} (h : b≤B) (s : Step f b) : Step f B := by
  have p : (2:ℤ)^b≤2^B := pow_le_pow_right₀ (by decide) h
  obtain ⟨z,ok,all|⟨j,small⟩⟩ := s
  · exact ⟨z,ok,Or.inl (fun i => (all i).trans p)⟩
  · exact ⟨z,ok,Or.inr ⟨j,small.trans p⟩⟩

theorem regular_or_adverse (f : Input n) (r : n≤4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (x : Point n) (h : Hit f x) :
    Step f (chartWidth S+pointBits S) ∨
    (∀ u : V n,(∀ i,0≤u i) → 0≤value (part 3 f) u) ∧
      ∃ u,Shell u ∧ value (part 3 f) u=0 ∧ value (inward f) u=0 ∧ value (part 2 f) u≤0 := by
  classical
  have parts := CubicRawBoundedThreshold.parts f (real x)
  by_cases neg : ∃ u∈box n,eval (high f) u<0
  · have a := CubicMomentRows.weight_nonneg (high f); have b := CubicMomentRows.weight_nonneg (low f)
    rw [parts.2] at m
    obtain ⟨y,size,yes⟩ := regular_witness (high f) (low f) (degrees f).1 (degrees f).2 r S
      (by omega) (by omega) (Or.inl neg) ⟨x,h.1,parts.1 ▸ h.2⟩
    apply Or.inl (widen f (by omega : chartWidth S≤_) _)
    exact ⟨y,⟨fun i => (size i).1,(CubicRawBoundedThreshold.parts f _).1.trans_le yes⟩,Or.inl (fun i => (size i).2)⟩
  push_neg at neg
  have c := copositive f neg
  by_cases reg : Regular f
  · left; apply widen f (Nat.le_add_left _ _)
    rcases local_reduction f r S m c reg (real x) (fun i => by dsimp [real]; exact_mod_cast h.1 i) h.2 with all|⟨j,s⟩
    · exact ⟨x,h,Or.inl (fun i => by have a := all i; dsimp only [real] at a; exact_mod_cast a)⟩
    · have le : sides S≤pointBits S := by unfold pointBits; omega
      have b : x j≤(2:ℤ)^sides S := by dsimp only [real] at s; exact_mod_cast s
      exact ⟨x,h,Or.inr ⟨j,b.trans (pow_le_pow_right₀ (by decide) le)⟩⟩
  · unfold Regular at reg; push_neg at reg; exact Or.inr ⟨c,reg⟩

theorem lift_slice (f : Input (n+1)) (S B U : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S) (s : Step f B)
    (next : ∀ g : Input n,CubicPolarChart.mass g≤(2:ℤ)^(3*B+S) → ∀ y,Hit g y → ∃ u,Hit g u ∧ boundedPoint U u) :
    ∃ v,Hit f v ∧ boundedPoint (B+U) v := by
  have grow {a b : ℕ} (h : a≤b) : (2:ℤ)^a≤2^b := pow_le_pow_right₀ (by decide) h
  obtain ⟨y,hy,all|⟨j,b⟩⟩ := s
  · exact ⟨y,hy,fun i => (all i).trans (grow (Nat.le_add_right ..))⟩
  let a := y j
  let w : Point n := j.removeNth y
  let g := CubicFreezeCoordinate.freeze j a f
  have eq : j.insertNth a w=y := Fin.insertNth_self_removeNth j y
  have ev (u : Point n) : value g (real u)=value f (real (j.insertNth a u)) := by
    rw [CubicFreezeCoordinate.correct]
    congr 1; funext i; refine j.succAboveCases ?_ (fun k => ?_) i <;> simp [real]
  have hg : Hit g w := ⟨fun i => hy.1 (j.succAbove i),by rw [ev,eq]; exact hy.2⟩
  have q := CubicFreezeCoordinate.mass j a f B (by rw [abs_of_nonneg (hy.1 j)]; exact b)
  have cap : CubicPolarChart.mass g≤(2:ℤ)^(3*B+S) := by
    rw [pow_add]; exact q.trans (mul_le_mul_of_nonneg_left m (pow_nonneg (by decide) _))
  obtain ⟨u,hu,small⟩ := next g cap w hg
  let v : Point (n+1) := j.insertNth a u
  have fit (i) : 0≤v i ∧ v i≤(2:ℤ)^(B+U) := by
    refine j.succAboveCases ?_ (fun k => ?_) i
    · simp only [v,Fin.insertNth_apply_same]; exact ⟨hy.1 j,b.trans (grow (Nat.le_add_right ..))⟩
    · simp only [v,Fin.insertNth_apply_succAbove]; exact ⟨hu.1 k,(small k).trans (grow (Nat.le_add_left ..))⟩
  exact ⟨v,⟨fun i => (fit i).1,(ev u) ▸ hu.2⟩,fun i => (fit i).2⟩

end CubicThresholdSlices
