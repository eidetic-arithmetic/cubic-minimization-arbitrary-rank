import CubicProofCodes

/-! The nondegeneracy conditions for a sign system can be tested on standard points of the two rational subspaces. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}
  {V W : Submodule ℝ* (Space ι)} {s : PowerSystem ι}

def Nice (V W : Submodule ℝ* (Space ι)) (R : PowerRow ι) :=
  Nonempty R.I ∧ (∀ i, R.a i ≠ 0) ∧ R.Separated V ∧ R.Avoids W

def Neat (V W : Submodule ℝ* (Space ι)) (s : PowerSystem ι) :=
  ∀ j, Nice V W (s.row j)

theorem neat : Neat d.V d.U s ↔ s.Clean d :=
  ⟨fun h => ⟨fun j => (h j).1,fun j => (h j).2.1,fun j => (h j).2.2.1,fun j => (h j).2.2.2⟩,
   fun h j => ⟨h.full j,h.coeff j,h.sep j,h.avoid j⟩⟩

theorem separated_std (R : PowerRow ι) (hV : RatSpace V) :
    R.Separated V ↔
      ∀ i k, i ≠ k → ∃ x, StdV x ∧ x ∈ V ∧ R.l i x ≠ R.l k x := by
  constructor
  · intro h i k hik
    obtain ⟨x,hx,he⟩ := h i k hik
    by_contra! hn
    have ht : V ≤ LinearMap.ker (R.l i - R.l k) := hV.induction fun y hy hr => by
      rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
      exact hn y hr.std hy
    exact he (sub_eq_zero.mp (LinearMap.mem_ker.mp (ht hx)))
  · intro h i k hik
    obtain ⟨x,-,hx,he⟩ := h i k hik
    exact ⟨x,hx,he⟩

theorem avoids_std (R : PowerRow ι) (hW : RatSpace W) :
    R.Avoids W ↔ ∀ i x, StdV x → x ∈ W → R.l i x = 0 :=
  ⟨fun h i _ _ hx => h i hx,fun h i => hW.induction fun x hx hr => h i x hr.std hx⟩

#print axioms neat
#print axioms separated_std
#print axioms avoids_std
end CubicMin.Machine.Powers
