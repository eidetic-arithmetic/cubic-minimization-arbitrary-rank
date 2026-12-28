import Squares.StairTest

/-! Completeness of the period tests, including the case of a zero
quadratic coefficient and the additional unit needed for coercivity. -/
noncomputable section
namespace Squares.One.Search
open Polynomial Filter Sheet Pencil

variable {strict : Bool}

theorem quadratic_ready {f : ℤ → ℤ} {b a : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (law : ∀ i, (f i : ℚ) = (f 0 : ℚ) + b*i + a*(i:ℚ)^2)
    (no : strict = true → ¬∀ i ≥ 0, f i = f 0) : Ready (toll strict) f := by
  have h₁ : (f 1 : ℚ) = (f 0 : ℚ) + b + a := by simpa using law 1
  have h₂ : (f 2 : ℚ) = (f 0 : ℚ) + b*2 + a*2^2 := by simpa using law 2
  have h₃ : (f 3 : ℚ) = (f 0 : ℚ) + b*3 + a*3^2 := by simpa using law 3
  refine ⟨?_,?_,?_⟩
  · have weak : f 0 ≤ f 1 := by apply Int.cast_le (R := ℚ) |>.mp; linarith only [h₁,ha,hb]
    by_cases e : strict = true
    · rw [e,show toll true = 1 by rfl]
      by_contra! hn
      have eq : f 1 = f 0 := by omega
      rw [eq] at h₁
      have ae : a = 0 := by linarith only [h₁,ha,hb]
      have be : b = 0 := by linarith only [h₁,ha,hb]
      apply no e
      intro i _
      apply Int.cast_injective (α := ℚ)
      simpa only [ae,be,zero_mul,add_zero] using law i
    simp [toll,e,weak]
  · apply Int.cast_le (R := ℚ) |>.mp
    push_cast
    linarith only [h₁,h₂,ha]
  apply Int.cast_le (R := ℚ) |>.mp
  push_cast
  linarith only [h₁,h₂,h₃]

variable {I : Type} [Fintype I] {F : Sheet I} {s : ℤ[X]} {D : ℤ}

theorem Clean.no_level (c : Clean strict F (epi s)) (hD : 1 ≤ D)
    (x t : ℤ) (ht : eval x s ≤ t) (v j : I → ℤ) :
    strict = true → ¬∀ i ≥ 0, climb F x t D v j i = climb F x t D v j 0 := by
  intro k h
  obtain ⟨m,hm⟩ := bddAbove_def.mp
    (((c.2 k (climb F x t D v j 0)).image (fun z => z.1.2)).bddAbove)
  let i := max 0 (m+1-t)
  have hi : 0 ≤ i := le_max_left _ _
  have hd := le_mul_of_one_le_left hi hD
  have e := hm (t+D*i) ⟨((x,t+D*i),v+i • j),⟨show eval x s ≤ t+D*i by omega,(h i hi).le⟩,rfl⟩
  unfold i at *
  omega

theorem Clean.no_escape (c : Clean strict F (epi s)) : ¬F.Escapes (epi s) :=
  fun e => Sheet.Bounded.not_unbounded ⟨0,c.1⟩ e.unbounded

variable [DecidableEq I] {P : Pencil (I → ℚ)} {e : I → ℚ}

theorem step_exists (g : P.Grid F 0 e) (safe : P.Safe s) (ha : P.a = 0)
    (hs : Tall s) (c : Clean strict F (epi s)) :
    ∃ D : ℤ, 0 < D ∧ ∃ j : I → ℤ, ∀ᶠ x in cofinite, StairTest strict F s D j x := by
  obtain ⟨z,p,h⟩ := safe.shift ha
  obtain ⟨D,hD,j,hj⟩ := clear_period e z
  have slope : ∀ᶠ x in cofinite, ∀ t : ℤ, eval x s ≤ t → ∀ v,
      0 ≤ P.priceStep e z p x t v := by
    rcases h.positive.eq_or_lt with hz|hp
    · exact Eventually.of_forall (g.slope_nonnegative h hD hj hz.symm c.no_escape)
    filter_upwards [h.rising safe hs hp] with x hx
    exact fun t ht v => (hx t ht _).le
  refine ⟨D,by omega,j,?_⟩
  filter_upwards [slope] with x hx
  intro r v
  let t := eval x s + r.val
  have ht : eval x s ≤ t := le_add_of_nonneg_right r.property.1
  have hd : 0 ≤ (D:ℚ) := by exact_mod_cast (show 0 ≤ D by omega)
  refine quadratic_ready (mul_nonneg h.positive (sq_nonneg (D:ℚ)))
    (mul_nonneg (hx t ht v) hd) ?_ (c.no_level hD x t ht v j)
  intro i
  change (climb F x t D v j i : ℚ) = (climb F x t D v j 0 : ℚ) + _ + _
  simp only [climb,mul_zero,add_zero,zero_smul]
  rw [g.law h hj]
  ring

end Squares.One.Search
