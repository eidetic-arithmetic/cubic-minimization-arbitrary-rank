import CubicInitial

/-! A lifted infinitesimal with strictly triangular corrections.
We first conjugate at an infinitesimal scale, then retain all the
linear equations by the same retraction on every matrix entry. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Hyperreal

variable {ι : Type} {d : Split ι} {D V : Op ι} {s : ℝ*}

structure Split.Triangular (d : Split ι) (D : Op ι) : Prop where
  high : ∀ x, D (d.A x) = (2 : ℝ*) • d.A x
  low : ∀ x, d.Y (D x) = -d.Y x
  middle : ∀ x, d.N (D (d.N x)) = 0

namespace Split
variable [Fintype ι]

omit [Fintype ι] in
theorem conjugate_A (hn : s ≠ 0) (x : Space ι) :
    (d.iso hn).conj V (d.A x) =
      d.A (V (d.A x)) + s^2 • d.N (V (d.A x)) + (s*s^2) • d.Y (V (d.A x)) := by
  rw [LinearEquiv.conj_apply_apply,iso_symm,sA,inv_inv,map_smul,iso_apply,scale_apply]
  simp only [map_smul,smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hn),one_smul]

omit [Fintype ι] in
theorem conjugate_Y (hn : s ≠ 0) (x : Space ι) :
    d.Y ((d.iso hn).conj V x) = d.Y (V ((s*s^2) • d.A x + s • d.N x + d.Y x)) := by
  rw [LinearEquiv.conj_apply_apply,iso_apply,Ys,iso_symm,scale_apply,inv_inv,
    ← map_smul, ← map_smul,smul_add,smul_add,smul_smul,smul_inv_smul₀ hn]

omit [Fintype ι] in
theorem conjugate_N (hn : s ≠ 0) (x : Space ι) :
    d.N ((d.iso hn).conj V (d.N x)) = d.N (V (d.N x)) := by
  rw [LinearEquiv.conj_apply_apply,iso_apply,Ns,iso_symm,sN]

theorem triangular_of_near (hd : d.Real) (hn : s ≠ 0) (hs : Tiny s)
    (hv : NearV (mat V) (mat d.E)) (π : Retraction) :
    d.Triangular (π.project ((d.iso hn).conj V)) := by
  let D := (d.iso hn).conj V
  have h2 : Tiny (s^2) := by simpa using hs.pow 2
  have h3 := hs.zero_mul h2.lim
  have ha : (π.project D).comp d.A = (2 : ℝ*) • d.A := by
    apply MapV.ext_std
    intro x hx
    change π.project D (d.A x) = (2 : ℝ*) • d.A x
    rw [π.project_apply D (hd.1 hx)]
    change π.vec ((d.iso hn).conj V (d.A x)) = _
    rw [conjugate_A hn]
    apply π.nearV
    have h := near_mat hv (hd.1 hx).near
    simpa only [zero_smul,add_zero,EA,map_smul,AA] using
      ((hd.1.eval h).add ((hd.N.eval h).smul h2)).add ((hd.2.eval h).smul h3)
  have hy : d.Y.comp (π.project D) = -d.Y := by
    apply MapV.ext_std
    intro x hx
    change d.Y (π.project D x) = -d.Y x
    rw [π.project_apply D hx,← π.map hd.2]
    change π.vec (d.Y ((d.iso hn).conj V x)) = _
    rw [conjugate_Y hn]
    apply π.nearV
    have hh := (((hd.1 hx).near.smul h3).add ((hd.N hx).near.smul hs)).add (hd.2 hx).near
    simpa only [zero_smul,zero_add,EY,map_neg,YY] using hd.2.eval (near_mat hv hh)
  have hm : d.N.comp ((π.project D).comp d.N) = 0 := by
    apply MapV.ext_std
    intro x hx
    change d.N (π.project D (d.N x)) = 0
    rw [π.project_apply D (hd.N hx),← π.map hd.N]
    change π.vec (d.N ((d.iso hn).conj V (d.N x))) = _
    rw [conjugate_N hn]
    apply π.nearV
    simpa only [EN,map_zero] using hd.N.eval (near_mat hv (hd.N hx).near)
  exact ⟨fun x => DFunLike.congr_fun ha x,fun x => DFunLike.congr_fun hy x,
    fun x => DFunLike.congr_fun hm x⟩

end Split

namespace Marked
variable {κ : Type} [Fintype ι] [Fintype κ] {f : Marked ι}

omit [Fintype κ] in
theorem lift_triangular (hf : f.Real) (hd : d.Real) (ha : f.Admissible d)
    (hr : (f.initial d).dim ≤ f.dim) :
    ∃ D, StdMap D ∧ f.Symmetry D ∧ d.Triangular D := by
  have ht : Tiny ε := by
    rw [← inv_omega]; exact huge_omega.inv
  have he : (f.initial d).dim ≤ (f.pull (d.scale ε)).dim :=
    hr.trans_eq (f.pull_dim (d.iso epsilon_ne_zero)).symm
  obtain ⟨V,hv,hs⟩ := (ha.limit hf hd epsilon_ne_zero ht).lift he hd.E ha.symmetry
  obtain ⟨π⟩ := has_retraction
  have hg : f.Symmetry ((d.iso epsilon_ne_zero).conj V) :=
    (f.change_pull (d.iso epsilon_ne_zero)).conj hs
  exact ⟨_,π.project_real _,hg.project hf π,Split.triangular_of_near hd epsilon_ne_zero ht hv π⟩

theorem frame_lift {G : Grid} {T : ℝ*} (hf : f.Real) (hd : d.Real)
    (ha : f.Admissible d) (e : IsoV κ ι) (hT : Huge T)
    (h : Related (G.Match T) (f.pull e.toLinearMap) ((f.initial d).pull e.toLinearMap)) :
    ∃ D, StdMap D ∧ f.Symmetry D ∧ d.Triangular D :=
  lift_triangular hf hd ha (frame_dim e hT h)

end Marked
#print axioms Marked.frame_lift
end CubicMin
