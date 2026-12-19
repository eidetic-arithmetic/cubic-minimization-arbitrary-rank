import CubicSignDomain

/-! The kernel of an equation of characters on integer exponents.
It is preserved by the logarithm matrix, even if the matrix entries
are transcendental. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.SignDomain
open Module
variable {ι : Type} [Fintype ι] {M : Op ι} (d : SignDomain M) {l : Form ι}

def cut (l : Form ι) : Submodule ℝ* (Space ι) :=
  Submodule.span ℝ* {x | x ∈ d.V ∧ RatV x ∧ l (M x) = 0}

omit [Fintype ι] in
theorem cut_le (l) : d.cut l ≤ d.V := Submodule.span_le.mpr fun _ hx => hx.1

omit [Fintype ι] in
theorem cut_zero (l) : d.cut l ≤ LinearMap.ker (l.comp M) :=
  Submodule.span_le.mpr fun _ hx => hx.2.2

omit [Fintype ι] in
theorem cut_mem {x} (hx : x ∈ d.V) (hr : RatV x) (he : l (M x) = 0) : x ∈ d.cut l :=
  Submodule.subset_span ⟨hx,hr,he⟩

theorem cut_ignore (hu : d.U ≤ LinearMap.ker l) : d.U ≤ d.cut l :=
  d.small.induction fun _ hx hr => d.cut_mem (d.incl hx) hr (hu (d.ignore hx))

theorem cut_move (h : LogEnvelope M) (hr : RatL l) : Invariant M (d.cut l) := by
  suffices d.cut l ≤ (d.cut l).comap M from fun _ hx => this hx
  apply Submodule.span_le.mpr
  rintro x ⟨hx,hq,he⟩
  have hv := d.big.contains (d.move hx)
  have hh : hull (M x) ≤ d.cut l := by
    refine (RatSpace.hull _).induction (fun y hy hq' => d.cut_mem (hv hy) hq' ?_)
    exact in_hull.mp (h.stable hq hy) hr he
  exact hh (hull_self _)

def restrict (h : LogEnvelope M) (hr : RatL l) (hu : d.U ≤ LinearMap.ker l) : SignDomain M where
  V := d.cut l
  U := d.U
  incl := d.cut_ignore hu
  big := RatSpace.span _ fun _ hx => hx.2.1
  small := d.small
  move := d.cut_move h hr
  ignore := d.ignore

theorem restrict_lt (h : LogEnvelope M) (hr : RatL l) (hu : d.U ≤ LinearMap.ker l)
    (hne : ∃ x ∈ d.V, l x ≠ 0) : (d.restrict h hr hu).degree < d.degree := by
  obtain ⟨x,hx,hl⟩ := hne
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp h.inj x
  have hh : d.cut l < d.V := by
    refine lt_of_le_of_ne (d.cut_le _) fun he => ?_
    have hm := d.move.back h.inj (hy.symm ▸ hx)
    exact hl (hy ▸ show l (M y) = 0 from d.cut_zero l (he.symm ▸ hm))
  have h₁ := Submodule.finrank_lt_finrank_of_lt hh
  have h₂ := Submodule.finrank_mono (d.cut_ignore hu)
  change finrank ℝ* (d.cut l) - finrank ℝ* d.U < finrank ℝ* d.V - finrank ℝ* d.U
  omega

#print axioms restrict_lt
end CubicMin.SignDomain
