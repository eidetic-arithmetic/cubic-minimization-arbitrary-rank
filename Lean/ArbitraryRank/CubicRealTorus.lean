import CubicLaurent
import CubicQuotientRows

/-! Quantifier elimination sees a positive real torus and monomial
equalities, including the quotient map. The logarithm matrix is absent
from this part of the computation. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {Γ ι : Type} [Fintype ι] {V : Submodule ℝ* (Space ι)}
  {M : Op ι} {d : SignDomain M} {x : Space Γ → Space ι}

theorem exponential_strict : StrictMono exponential := by
  intro x y h
  have he := (lt_add_of_pos_left (1:ℝ*) (sub_pos.mpr h)).trans_le (exponential_bound _)
  rwa [exponential_sub,one_lt_div (exponential_pos _)] at he

def PositivePart (V : Submodule ℝ* (Space ι)) (w : Space ι) : Prop :=
  ∃ y ∈ V, StdV y ∧ exponentiate y = w

namespace RCF

def Tuple.positivePart (a : Tuple x) (h : RatSpace V) :
    Check fun u => PositivePart V (x u) := by
  let K := h.integral.choose
  let : Fintype K := h.integral.choose_spec.choose
  let l : K → Form ι := h.integral.choose_spec.choose_spec.choose
  have hl : (∀ i, IntL (l i)) ∧ ∀ y, y ∈ V ↔ ∀ i, l i y = 0 :=
    h.integral.choose_spec.choose_spec.choose_spec
  let c := Check.each fun i => Expr.zero.lt (a.get i)
  let e := Check.each fun i => (a.characterAt (hl.1 i)).eq Expr.one
  refine (c.both e).congr fun u hu => ⟨?_,?_⟩
  · rintro ⟨hp,he⟩
    obtain ⟨y,hy,hy'⟩ := exists_log (a.std hu) hp
    refine ⟨y,(hl.2 y).mpr fun i => ?_,hy,hy'⟩
    apply exponential_strict.injective
    rw [← character_exp (hl.1 i),hy',he,exponential_zero]
  · rintro ⟨y,hy,_,he⟩
    constructor
    · intro i
      rw [← he]
      exact exponential_pos _
    · intro i
      rw [← he,character_exp,(hl.2 y).mp hy,exponential_zero]

end RCF
namespace SignDomain.QuotientRows
open RCF

def fiber (q : d.QuotientRows) (s : PowerSystem ι) (u : Space q.K) : Prop :=
  ∃ w, StdV w ∧ PositivePart d.V w ∧ s.polynomial w ∧
    ∀ i, character _ (q.integral.row i) w = u i

def project (q : d.QuotientRows) (s : PowerSystem ι) : Check (q.fiber s) := by
  let a : Tuple (fun u : Space (q.K ⊕ ι) => u ∘ Sum.inr) := Tuple.last
  exact Check.exV (fun u w => PositivePart d.V w ∧ s.polynomial w ∧
    ∀ i, character _ (q.integral.row i) w = u i)
    ((a.positivePart d.big).both ((a.polynomial s).both (Check.each fun i =>
      (a.characterAt (q.integral.row i)).eq (Expr.var (Sum.inl i)))))

theorem fiber_iff (q : d.QuotientRows) (s : PowerSystem ι) {z : Space ι}
    (hz : z ∈ d.V) (hs : StdV z) :
    q.fiber s (exponentiate (q.p z)) ↔ ∃ h ∈ d.U, StdV h ∧ s.Pass (z+h) := by
  constructor
  · rintro ⟨_,_,⟨y,hy,hy',rfl⟩,he,hc⟩
    have hh : q.p y = q.p z := by
      funext i
      apply exponential_strict.injective
      simpa only [character_exp,exponentiate,LinearMap.comp_apply,coord_apply] using hc i
    refine ⟨y-z,(q.ker _ (d.V.sub_mem hy hz)).mp ?_,hy'.sub hs,?_⟩
    · rw [map_sub,hh,sub_self]
    · rw [add_sub_cancel]
      exact (s.polynomial_exp y).mp he
  · rintro ⟨h,hh,hr,hp⟩
    have hi := hs.add hr
    refine ⟨_,hi.exponentiate,⟨_,d.V.add_mem hz (d.incl hh),hi,rfl⟩,
      (s.polynomial_exp _).mpr hp,fun i => ?_⟩
    rw [character_exp,LinearMap.comp_apply,map_add,(q.ker h (d.incl hh)).mpr hh,add_zero]
    rfl

#print axioms fiber_iff
end SignDomain.QuotientRows
end CubicMin
