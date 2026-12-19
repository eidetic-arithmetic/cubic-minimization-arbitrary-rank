import CubicAxis
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Absence of rational weights. A rational eigenvalue on a rational
infinitesimal symmetry doubles in absolute value under the polar map,
unless its rational eigenvector lies on the singular axis. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Module End
variable {ι : Type} [Fintype ι] {a : ℝ*} {L : Op ι} {u v : Space ι} {f : Marked ι}

theorem RatMap.eigenvector (hL : RatMap L) (ha : RatVal a) (he : HasEigenvalue L a) :
    ∃ v, RatV v ∧ v ≠ 0 ∧ L v = a • v := by
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  obtain ⟨v,hv,hn,hv'⟩ := clear_relations hx.2
  refine ⟨v,hv.rat,hn,funext fun i => sub_eq_zero.mp ?_⟩
  let l : Form ι := (coord i).comp (L - a • (LinearMap.id : Op ι))
  have hl : RatL l := fun j =>
    (hL (unitV_zed j).rat i).sub (ha.mul ((unitV_zed j).rat i))
  exact hv' hl (by simp [l,hx.apply_eq_smul])

namespace Marked.Axis

theorem double (h : f.Axis u) (hr : RatMap L) (hs : f.Symmetry L)
    (ha : RatVal a) (hn : a ≠ 0) (he : HasEigenvalue L a) : HasEigenvalue L (-2*a) := by
  obtain ⟨v,hv,hv',hl⟩ := hr.eigenvector ha he
  have ht : f.time v = 0 := by
    have hh := hs.1 v
    rw [hl,map_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn
  have hb : f.B u v v ≠ 0 := fun h0 => hv' (h.irrational hv ⟨ht,h0⟩)
  rw [hasEigenvalue_iff,eigenspace_def,Ne,LinearMap.ker_eq_bot,LinearMap.injective_iff_surjective]
  intro hsur
  obtain ⟨w,hw⟩ := hsur u
  change L w - (-2*a) • w = u at hw
  have h1 := hs.2 w v v
  rw [jet_apply,hl] at h1
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h1
  apply hb
  rw [← hw,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,map_smul,
    LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul]
  linarith only [h1]

theorem no_split (h : f.Axis u) (hr : RatMap L) (hs : f.Symmetry L)
    (ha : RatVal a) (he : HasEigenvalue L a) : a = 0 := by
  by_contra hn
  let S := {r : ℝ* | HasEigenvalue L r ∧ RatVal r ∧ r ≠ 0}
  have hfin : S.Finite := (finite_hasEigenvalue L).subset fun _ hx => hx.1
  obtain ⟨r,⟨hr',ha',hn'⟩,hm⟩ := hfin.exists_maximalFor abs S ⟨a,he,ha,hn⟩
  have hmem : -2*r ∈ S :=
    ⟨h.double hr hs ha' hn' hr',(RatVal.mul (show RatVal (-2) from ⟨-2,by norm_num⟩) ha'),
      mul_ne_zero (by norm_num) hn'⟩
  have hlt : |r| < |-2*r| := by
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0 : ℝ*) < 2)]
    linarith only [abs_pos.mpr hn']
  exact hlt.not_ge (hm hmem hlt.le)

theorem nonsingular (h : f.Axis u) (hr : RatMap L) (hs : f.Symmetry L)
    (ha : RatVal a) (hn : a ≠ 0) (he : L v = a • v) : v = 0 := by
  by_contra hv
  exact hn (h.no_split hr hs ha (hasEigenvalue_of_hasEigenvector
    (x := v) ⟨mem_eigenspace_iff.mpr he,hv⟩))

end Marked.Axis
#print axioms Marked.Axis.no_split
end CubicMin
