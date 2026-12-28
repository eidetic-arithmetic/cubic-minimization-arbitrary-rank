import Squares.StairComplete

/-! Finite search parameters for the comparison outside a central interval. -/

namespace Squares.One.Search
open Polynomial Set Sheet Curve Filter Cubic
variable {I : Type} [Fintype I] [DecidableEq I] {strict : Bool}
  {F : Sheet I} {s : ℤ[X]} {D N : ℤ}

theorem exists_cut {P : ℤ → Prop} (h : ∀ᶠ x in cofinite, P x) :
    ∃ N : ℤ, ∀ x ∉ Icc (-N) N, P x := by
  obtain ⟨m,hm⟩ := bddAbove_def.mp (((eventually_cofinite.mp h).image (fun x => |x|)).bddAbove)
  refine ⟨m,fun x hx => ?_⟩
  by_contra bad
  exact hx (abs_le.mp (hm _ ⟨x,bad,rfl⟩))

def bothTails {P : ℤ → Prop} (trial : ∀ u : Curve, Seek (∀ n ≥ 0, P (u n))) (N : ℤ) :
    Seek (∀ x ∉ Icc (-N) N, P x) :=
  let u := k (N+1)+var
  ((trial u).both (trial (-u))).iff (by
    simp only [u,plus_run,k_run,var_run,minus_run,mem_Icc]
    constructor
    · rintro ⟨a,b⟩ x hx
      by_cases e : N < x
      · simpa only [show N+1+(x-(N+1)) = x by omega] using a (x-(N+1)) (by omega)
      simpa only [show -(N+1+(-x-(N+1))) = x by omega] using b (-x-(N+1)) (by omega)
    exact fun h => ⟨fun n hn => h _ (by omega),fun n hn => h _ (by omega)⟩)

def SliceTest (P : ℤ → Prop) (strict : Bool) (F : Sheet I) (s : ℤ[X]) (D : ℤ) :=
  (∀ᶠ x in cofinite, P x) ∧ Clean strict F (band s D) ∧
    ∃ N, (∀ x ∉ Icc (-N) N, P x) ∧ Clean strict F (⋃ x ∈ Icc (-N) N, column s x)

omit [DecidableEq I] in
theorem Clean.slice (c : Clean strict F (epi s)) {P : ℤ → Prop} (h : ∀ᶠ x in cofinite, P x) :
    SliceTest P strict F s D := by
  obtain ⟨n,hn⟩ := exists_cut h
  exact ⟨h,c.subset (band_sub _ _),n,hn,c.subset (columns_sub _ _)⟩

theorem SliceTest.clean {P : ℤ → Prop} {f : Objective I} {a : Core f}
    (test : SliceTest P strict (sheet a) s D) (hD : 0 < D)
    (valid : ∀ x, P x → Moves strict (sheet a) s D x) : Clean strict (sheet a) (epi s) := by
  obtain ⟨_,band,N,hn,early⟩ := test
  exact compare_clean (N := N) ⟨hD,band,early,fun x hx => valid _ (hn x hx)⟩

namespace Cost
variable (G : Input I) (h : Core G.base) (strict : Bool) (s : Curve)

def testSlice {P : ℤ → Prop} (D : ℤ) (trial : ∀ u : Curve, Seek (∀ n ≥ 0, P (u n))) :
    Seek (SliceTest P strict (sheet h) s.poly D) :=
  ((G.testBand h strict s D).both ((Supply.coded ℤ).some fun N =>
    (bothTails trial N).both (G.testColumns h strict s N))).iff (by
      refine ⟨fun a => ⟨?_,a⟩,fun a => a.2⟩
      obtain ⟨N,t,_⟩ := a.2
      apply eventually_cofinite.mpr
      apply (finite_Icc (-N) N).subset
      exact fun x hx => by_contra fun h' => hx (t x h'))

def Periodic := ∃ D : ℤ, 0 < D ∧ ∃ j : I → ℤ,
  SliceTest (StairTest strict (sheet h) s.poly D j) strict (sheet h) s.poly D

def periodic : Seek (G.Periodic h strict s) :=
  (Supply.coded ℤ).some fun D => (Seek.check (0 < D)).both
    (((Supply.coded ℤ).vec I).some fun j =>
      G.testSlice h strict s D (G.stairRay h strict s D j))

theorem Periodic.clean {G : Input I} {h : Core G.base} {strict : Bool} {s : Curve}
    (a : G.Periodic h strict s) : Clean strict (sheet h) (epi s.poly) := by
  obtain ⟨D,hD,j,test⟩ := a
  exact test.clean hD (fun _ => G.stair_moves h hD)

end Cost
end Squares.One.Search
