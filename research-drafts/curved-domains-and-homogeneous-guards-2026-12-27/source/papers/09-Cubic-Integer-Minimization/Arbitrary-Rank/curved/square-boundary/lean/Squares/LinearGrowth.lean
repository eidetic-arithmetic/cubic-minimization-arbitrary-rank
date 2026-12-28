import Squares.DriftSearch

/-!
For one-parameter families, a coercive cost dominates a positive multiple
of its nonnegative parameter up to a constant. Conversely, this single
test controls the union of all fixed-parameter sublevels.
-/

namespace Squares.One.Problem
open Filter Polynomial Search
variable {I : Type} [Fintype I] {Q : Problem I}

theorem Branch.linear {P a : ℤ} (h : Q.Branch P a) (hc : Q.Coercive) :
    ∀ᶠ D in atTop, ∀ᶠ x in atTop, P ∣ x-a → ∀ z, x ≤ D * Q.val x z := by
  obtain ⟨g,d,hd,low,s,hs,v,att⟩ := h
  obtain ⟨hu,hf⟩ := (coercive_iff _).mp hc
  have rise : Rises g := by
    intro m
    have later := progress_increases a hs (high_tail hu hf |m|)
    have pass : ∀ᶠ x in atTop, (eval x g ≤ m ↔ False) := by
      obtain ⟨b,hb⟩ := eventually_negative (g-C (m+1))
      have e : b ≠ true := by
        intro he
        obtain ⟨t,ht,ht',ht''⟩ := (later.and
          ((progress_increases a hs hb).and (eventually_ge_atTop 0))).exists
        have neg := ht'.mpr he
        rw [eval_sub,eval_C,att _ ht''] at neg
        have hi := mul_le_mul_of_nonneg_right (show 1 ≤ d from hd)
          ((abs_nonneg m).trans (ht (evalVec t v)).le)
        have bound := ht (evalVec t v)
        have := le_abs_self m
        omega
      filter_upwards [hb] with x hx
      rw [eval_sub,eval_C] at hx
      exact iff_false_intro fun h' => e (hx.mp (by omega))
    exact pass.mono fun _ e => lt_of_not_ge (fun h' => (e.mp h').elim)
  have drop : Drops (-g) := by
    intro m
    simpa only [eval_neg,neg_lt] using rise (-m)
  filter_upwards [eventually_ge_atTop (2*d)] with D hD
  filter_upwards [(linear_drop _).mp drop,eventually_ge_atTop a,
    high_tail hu hf 0] with x hx xa hp
  intro hP z
  rw [eval_neg] at hx
  have bound := low _ xa hP z
  have gt := mul_le_mul_of_nonneg_right hD (hp z).le
  linarith only [hx,bound,gt]

theorem Coercive.linear (h : Q.Coercive) :
    ∃ D : ℤ, 0 < D ∧ ∃ K, ∀ x ≥ 0, ∀ z, x ≤ D * Q.val x z + K := by
  have hu := ((coercive_iff Q).mp h).1
  obtain ⟨P,hP,hb⟩ := Q.branches (progressions hu)
  have large : ∀ᶠ D in atTop, ∀ᶠ x in atTop, ∀ z, x ≤ D * Q.val x z :=
    glue_period (R := fun D x => ∀ z, x ≤ D * Q.val x z) hP
      (hb.mono fun _ ha => ha.linear h)
  obtain ⟨D,hD,hl⟩ := ((eventually_gt_atTop 0).and large).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  obtain ⟨a,_,v,hm⟩ := attained hu
  refine ⟨D,hD,max 0 (N-D*Q.val a v),fun x hx z => ?_⟩
  rcases le_or_gt N x with hi|hi
  · exact (hN x hi z).trans (le_add_of_nonneg_right (le_max_left _ _))
  have := mul_le_mul_of_nonneg_left (hm x hx z) hD.le
  omega

theorem linear_finite {D K : ℤ} (hd : 0 < D)
    (h : ∀ x ≥ 0, ∀ z, x ≤ D * Q.val x z + K)
    (fiber : ∀ x ≥ 0, ∀ m, {z | Q.val x z ≤ m}.Finite) : Q.Coercive := by
  intro m
  let sets := fun x => (fun z => (x,z)) '' {z | Q.val x z ≤ m}
  apply ((Set.finite_Icc 0 (D*m+K)).biUnion (t := sets)
    (fun x hx => (fiber x hx.1 m).image _)).subset
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  have high := (h x hx z).trans (add_le_add_left (mul_le_mul_of_nonneg_left hz hd.le) K)
  exact Set.mem_biUnion ⟨hx,high⟩ ⟨z,hz,rfl⟩

end Squares.One.Problem
