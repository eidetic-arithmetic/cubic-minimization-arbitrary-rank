import CubicRealCount

/-! Eliminate one real coordinate from a finite conjunction of sign
conditions. A zero specialization contributes the factor 1 to the
sampling polynomial. It keeps its original sign in every test. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Polynomial Filter
variable {Γ : Type}

def skipZero (p : ℝ[X]) := p + C (flag (p.leadingCoeff = 0))
theorem skipZero_eq {p : ℝ[X]} (h : p ≠ 0) : skipZero p = p := by
  rw [skipZero,flag_false (leadingCoeff_ne_zero.mpr h),map_zero,add_zero]

theorem skipZero_ne (p : ℝ[X]) : skipZero p ≠ 0 := by
  by_cases h : p = 0
  · simp [skipZero,h,flag]
  rwa [skipZero_eq h]

def cutPoly (l : List (Condition Γ)) (y : Env Γ) :=
  (l.map fun a => skipZero (a.poly y)).prod

def cutSeries (l : List (Condition Γ)) : Series (cutPoly l) :=
  Series.listProd (fun a => a.series.add (.const a.series.lead.vanishes)) l

theorem cut_ne (l : List (Condition Γ)) (y : Env Γ) : cutPoly l y ≠ 0 := by
  apply List.prod_ne_zero
  rintro h
  obtain ⟨a,_,he⟩ := List.mem_map.mp h
  exact skipZero_ne _ he

theorem cut_covers (l : List (Condition Γ)) (y : Env Γ) (a : Condition Γ) (ha : a ∈ l)
    {x} (hx : x ∈ zeros (a.poly y)) : x ∈ zeros (cutPoly l y) := by
  have hp := ne_zero_of_mem_roots (Multiset.mem_toFinset.mp hx)
  have h : a.poly y ∣ cutPoly l y :=
    List.dvd_prod (List.mem_map.mpr ⟨a,ha,skipZero_eq hp⟩)
  rw [mem_zeros (cut_ne l y)]
  obtain ⟨r,hr⟩ := h
  rw [hr,eval_mul,(mem_zeros hp).mp hx,zero_mul]

theorem cut_between (l : List (Condition Γ)) (y : Env Γ) :
    Between (cutPoly l y) (passes l y) := by
  intro s hs h x hx z hz hp a ha
  rw [← accepts_sign,← constant_sign hs
    (fun t ht hh => h t ht (cut_covers l y a ha hh)) hx hz,accepts_sign]
  exact hp a ha

def tailPass (e : ℝ[X] → ℝ) (l : List (Condition Γ)) (y : Env Γ) :=
  ∀ a ∈ l, accepts a.b (e (a.poly y))

theorem tail_spec {u : Filter ℝ} {e : ℝ[X] → ℝ}
    (he : ∀ p : ℝ[X], ∀ᶠ x in u, sg (p.eval x) = e p)
    (l : List (Condition Γ)) (y : Env Γ) :
    ∀ᶠ x in u, passes l y x ↔ tailPass e l y := by
  have h : ∀ᶠ x in u, ∀ a ∈ l, sg ((a.poly y).eval x) = e (a.poly y) :=
    (eventually_all_finite l.finite_toSet).mpr fun _ _ => he _
  filter_upwards [h] with x hx
  have hh (a : Condition Γ) (ha : a ∈ l) :
      accepts a.b ((a.poly y).eval x) ↔ accepts a.b (e (a.poly y)) := by
    rw [← hx a ha,accepts_sign]
  exact ⟨fun h a ha => (hh a ha).mp (h a ha),fun h a ha => (hh a ha).mpr (h a ha)⟩

def line (l : List (Condition Γ)) : Test fun y => ∃ x, passes l y x := by
  let a := cutSeries l
  have b : Test (tailPass negEnd l) :=
    Test.allList (fun c => c.series.back.accept c.b) l
  have t : Test (tailPass posEnd l) :=
    Test.allList (fun c => c.series.front.accept c.b) l
  exact Test.congr (Test.either (checkRoots a l)
    (Test.either (checkRoots a.deriv l) (Test.either b t)))
    fun y => (sample (cut_between l y) (tail_spec onBot l y) (tail_spec onTop l y)).symm

#print axioms line
end CubicMin.RealQE
