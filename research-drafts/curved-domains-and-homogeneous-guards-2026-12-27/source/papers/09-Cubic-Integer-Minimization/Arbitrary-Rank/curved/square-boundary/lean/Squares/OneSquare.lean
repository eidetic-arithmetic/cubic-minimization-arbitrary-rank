import Squares.Transfer

/-!
One squared coordinate, with no restriction on the finite free dimension.
The input is an ordinary multivariate polynomial over the integers. Neither
slices nor structural properties of its coefficient matrices are supplied.
-/
noncomputable section
namespace Squares.One.Cubic
open Polynomial Filter Set Squares.One.Lattice

variable {I : Type} {f : MvPolynomial (Var I) ℤ} {R : Sheet.Region}

theorem cubic_falls (a b c d : ℤ) (hd : d < 0) (m : ℤ) :
    ∀ᶠ n : ℤ in atTop, a*n^2 + b*n + c + n^3*d < m := by
  have neg : 0 < -(d : ℚ) := by exact_mod_cast neg_pos.mpr hd
  have down := (PolySeq.quadratic ((c : ℚ)-m) (b : ℚ) (a : ℚ)).dominated
    (m := 3) (by decide) neg
  filter_upwards [down.filter_mono atTop_le_cofinite,eventually_ge_atTop 0] with n hn hp
  rw [abs_of_nonneg (show (0 : ℚ) ≤ n by exact_mod_cast hp)] at hn
  simp only [smul_eq_mul] at hn
  apply Int.cast_lt (R := ℚ) |>.mp
  push_cast
  linarith only [(abs_lt.mp hn).2]

theorem pure_descent {g : Objective I} {u : (I → ℤ) → ℤ} (hg : Core g)
    (hu : ∀ k : ℤ, ∀ v, u (k • v) = k^3 * u v)
    (he : ∀ x t v, read f x t v = g x t v + u v)
    (nonzero : ¬ ∀ v, u v = 0) (hne : R.Nonempty) : Descent (domain I R) (value f) := by
  obtain ⟨⟨x,t⟩,ht⟩ := hne
  have exists_neg : ∃ v, u v < 0 := by
    obtain ⟨v,hv⟩ := not_forall.mp nonzero
    rcases lt_or_gt_of_ne hv with h|h
    · exact ⟨v,h⟩
    exact ⟨(-1 : ℤ) • v,by rw [hu]; linarith⟩
  obtain ⟨v,hv⟩ := exists_neg
  obtain ⟨a,b,c,hl⟩ := hg.line x t v
  let w := fun i => X * C (v i)
  refine ⟨join (C x) (C t) w,fun n _ => ?_,fun m => ?_⟩
  · rw [eval_join,eval_C,eval_C]
    exact ht
  filter_upwards [cubic_falls a b c (u v) hv m] with n hn
  have eq : evalVec n w = n • v := by funext i; simp [evalVec,w]
  rw [eval_join,eval_C,eval_C,eq]
  change read f x t (n • v) < m
  rwa [he,hl,hu]

variable [Fintype I]

theorem resolve (h : f.totalDegree ≤ 3) (hne : R.Nonempty)
    (base : ∀ a : Core (read f), (sheet a).Regular R) :
    Resolved (domain I R) (value f) := by
  obtain ⟨g,u,hg,hu,he⟩ := split f h
  by_cases hz : ∀ v, u v = 0
  · have eq : read f = g := by
      funext x t v
      rw [he,hz,add_zero]
    rw [← eq] at hg
    exact hg.transfer (base hg)
  exact (pure_descent hg hu he hz hne).resolved

/-- Arbitrary integral graph, including a polynomial of odd degree. -/
theorem graph (h : f.totalDegree ≤ 3) (s : ℤ[X]) :
    Resolved {z | z Var.t = eval (z Var.x) s} (value f) :=
  resolve h (Sheet.graph_nonempty s) (fun _ => Sheet.regular_graph _ s)

/-- The epigraph needs only a positive quadratic lower bound on the tails. -/
theorem epigraph (h : f.totalDegree ≤ 3) {s : ℤ[X]} (hs : Tall s) :
    Resolved {z | eval (z Var.x) s ≤ z Var.t} (value f) :=
  resolve h (Sheet.epi_nonempty s) (fun a => a.regular hs)

def region (I : Type) (boundary : Bool) (s : ℤ[X]) : Set (Var I → ℤ) :=
  {z | if boundary then z .t = eval (z .x) s else eval (z .x) s ≤ z .t}

theorem region_nonempty (I : Type) (bd : Bool) (s : ℤ[X]) : (region I bd s).Nonempty :=
  ⟨join 0 (eval 0 s) 0,by cases bd <;> simp [region,join]⟩

theorem resolved (h : f.totalDegree ≤ 3) (bd : Bool) {s : ℤ[X]} (hs : Tall s) :
    Resolved (region I bd s) (value f) := by
  cases bd
  · exact epigraph h hs
  exact graph h s

/-- The alternatives in the original, unscaled, independent coordinates. -/
theorem one_square (f : MvPolynomial (Var I) ℤ) (h : f.totalDegree ≤ 3)
    (a b c : ℤ) (ha : 0 < a) (bd : Bool) :
    let D := region I bd (C a * X^2 + C b * X + C c)
    let g := value f
    (Unbounded D g ∧ Descent D g) ∨
      (Minimum D g ∧ Flat D g ∧ ¬ Coercive D g) ∨
      (Minimum D g ∧ Coercive D g) :=
  (resolved h bd (Tall.quadratic ha b c)).cases (region_nonempty I bd _)

end Squares.One.Cubic
