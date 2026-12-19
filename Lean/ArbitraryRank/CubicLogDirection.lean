import CubicLogIndependence
import CubicLogEnvelope
import CubicFactorField

/-! For a logarithm matrix M from the orbit construction, and a
rational target v, the rational relations on the entries of M⁻¹v
are exactly those on Mv. The argument uses the log independence
hypothesis only for one inclusion. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι : Type} [Fintype ι] {M T : Op ι} {x y v : Space ι}

def Invariant (M : Op ι) (V : Submodule ℝ* (Space ι)) : Prop :=
  ∀ ⦃x⦄, x ∈ V → M x ∈ V

theorem Invariant.back {V : Submodule ℝ* (Space ι)}
    (hv : Invariant M V) (hm : Function.Injective M) (hy : M y ∈ V) : y ∈ V := by
  let L : V →ₗ[ℝ*] V := M.restrict fun _ h => hv h
  have hi : Function.Injective L := fun _ _ he => Subtype.ext (hm (congrArg Subtype.val he))
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp hi ⟨_,hy⟩
  exact (hm (show M u.val = M y from congrArg Subtype.val hu)) ▸ u.property

theorem eval_hull (hv : RatV v) (ht : mat T ∈ hull (mat M)) : T v ∈ hull (M v) := by
  let f : MapV (ι × ι) ι := {
    toFun := fun X => lin X v
    map_add' := fun _ _ => by rw [lin_add,LinearMap.add_apply]
    map_smul' := fun _ _ => by rw [lin_smul,LinearMap.smul_apply];rfl }
  have hr : RatMap f := by
    intro X hx i
    change RatVal (lin X v i)
    rw [lin_apply]
    exact RatVal.sum fun j _ => (hv _).mul (hx _)
  simpa only [f,LinearMap.coe_mk,AddHom.coe_mk,lin_mat] using hull_map hr ht

namespace LogEnvelope

theorem stable (h : LogEnvelope M) (hv : RatV v) : Invariant M (hull (M v)) := by
  intro y hy
  refine h.acts _ (fun T ht x hx => ?_) _ hy
  exact hull_le (eval_hull hv ht.2) (hull_map ht.1 hx)

theorem reverse (h : LogEnvelope M) (hv : RatV v) (he : M x = v) :
    hull x ≤ hull (M v) := by
  have hi := h.stable hv
  apply hull_le
  apply hi.back h.inj
  rw [he]
  exact hi.back h.inj (hull_self _)

theorem vary (h : LogEnvelope M) (S : RealLogIndependence) (hl : ∀ i, IsRealLog (mat M i))
    (ht : PreservesRows M T) (hx : RatV (M x)) : T x ∈ hull x := by
  obtain ⟨δ,hd⟩ := S.derivative hl (h.right ht)
  have he : δ.operator M = M.comp T := by rw [Delta.operator,hd,lin_mat]
  have hz : δ.vec (M x) = 0 := by
    funext i
    have hh := δ.rational_mul (hx i) 1
    rw [δ.one,zero_mul,one_mul] at hh
    exact hh
  rw [δ.op_apply,he,LinearMap.comp_apply,← map_add] at hz
  have he' := h.inj (hz.trans (map_zero _).symm)
  rw [eq_neg_of_add_eq_zero_left he']
  exact (hull x).neg_mem (hull_delta x δ)

theorem transfer (h : LogEnvelope M) (S : RealLogIndependence)
    (hl : ∀ i, IsRealLog (mat M i)) (hv : RatV v) (he : M x = v) :
    hull x = hull (M v) := by
  have hs : Invariant M (hull x) := by
    intro y hy
    refine h.acts _ (fun T ht z hz => ?_) _ hy
    exact hull_le (h.vary S hl ht (he.symm ▸ hv)) (hull_map ht.1 hz)
  refine le_antisymm (h.reverse hv he) (hull_le (hs ?_))
  rw [← he]
  exact hs (hull_self _)

end LogEnvelope
#print axioms LogEnvelope.transfer
end CubicMin
