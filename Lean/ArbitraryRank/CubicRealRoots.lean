import CubicAlgebraic

/-! Every hyperreal algebraic over the rationals belongs to the
standard copy of the reals, by finiteness of the root set. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter Polynomial
variable {x : ℝ*} {f : ℕ → ℝ*}

theorem Track.pow (h : Track f x) (k : ℕ) : Track (fun n => (f n)^k) (x^k) := by
  induction k with
  | zero => simpa using Std.one.track
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem Track.poly (h : Track f x) (p : ℚ[X]) :
    Track (fun n => aeval (f n) p) (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial k c =>
    have hs : Std (algebraMap ℚ ℝ* c) := RatVal.std ⟨c,rfl⟩
    simpa only [aeval_monomial] using hs.track.mul (h.pow k)

theorem alg_of_algebraic (h : IsAlgebraic ℚ x) : Alg x := by
  classical
  refine alg_iff.mpr ⟨?_,h⟩
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨f,hf⟩ := track x
  let s := (p.aroots ℝ*).toFinset.filter Std
  by_contra hn
  have ht : ∀ᶠ n in along, ∀ a : ↥s, ¬(f n = a.val) := by
    apply eventually_all.mpr
    intro a
    have ha := (Finset.mem_filter.mp a.property).2
    apply Ultrafilter.eventually_not.mpr
    intro h'
    exact hn (((hf.eq ha.track).mpr h').symm ▸ ha)
  obtain ⟨n,hn,he⟩ := (ht.and ((hf.poly p).zero.mp he)).exists
  exact hn ⟨f n,Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp,he⟩),hf.real n⟩⟩ rfl

#print axioms alg_of_algebraic
end CubicMin
