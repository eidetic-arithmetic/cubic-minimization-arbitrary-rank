import CubicLogDense
import CubicSubspaceTest

/-! In an exponent problem, V is the variable space and U is a
subspace of directions ignored by every character. A ratio equation
shrinks V. A leading sign test enlarges U. Both decrease the same
integer, with no choice of a complementary lattice. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Module
variable {ι : Type} [Fintype ι] {M : Op ι} {v : Space ι}

structure SignDomain (M : Op ι) where
  V : Submodule ℝ* (Space ι)
  U : Submodule ℝ* (Space ι)
  incl : U ≤ V
  big : RatSpace V
  small : RatSpace U
  move : Invariant M V
  ignore : Invariant M U

namespace SignDomain

def start (M : Op ι) : SignDomain M where
  V := ⊤
  U := ⊥
  incl := bot_le
  big := RatSpace.top
  small := RatSpace.bot
  move := fun _ _ => trivial
  ignore := by
    intro x hx
    rw [show x = 0 from hx,map_zero]
    exact Submodule.zero_mem _

def degree (d : SignDomain M) : ℕ := finrank ℝ* d.V - finrank ℝ* d.U

variable (d : SignDomain M)
structure Direction (d : SignDomain M) (v : Space ι) : Prop where
  rat : RatV v
  mem : v ∈ d.V
  out : v ∉ d.U

def enlarge (h : LogEnvelope M) (hv : d.Direction v) : SignDomain M where
  V := d.V
  U := d.U ⊔ hull (M v)
  incl := sup_le d.incl (d.big.contains (d.move hv.mem))
  big := d.big
  small := d.small.sup (RatSpace.hull _)
  move := d.move
  ignore := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (d.ignore ha) (h.stable hv.rat hb)

theorem enlarge_lt (h : LogEnvelope M) (hv : d.Direction v) :
    (d.enlarge h hv).degree < d.degree := by
  let w := d.enlarge h hv
  have ha : d.U < w.U := by
    refine lt_of_le_of_ne le_sup_left fun he => ?_
    have hm : M v ∈ w.U := (show hull (M v) ≤ w.U from le_sup_right) (hull_self _)
    exact hv.out (d.ignore.back h.inj (he.symm ▸ hm))
  have h₁ := Submodule.finrank_lt_finrank_of_lt ha
  have h₂ := Submodule.finrank_mono w.incl
  change finrank ℝ* w.U ≤ finrank ℝ* d.V at h₂
  change finrank ℝ* d.V - finrank ℝ* w.U < finrank ℝ* d.V - finrank ℝ* d.U
  omega

end SignDomain
#print axioms SignDomain.enlarge_lt
end CubicMin
