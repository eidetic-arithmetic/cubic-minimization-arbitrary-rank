import CubicGrading

/-! In a real grading the leading range is intrinsic. Every complex Lie
element preserves it, hence also every conjugate range. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι : Type} {F : Tensor ι} {P Q L A B : M ι}
  {f : Marked ι} {u : Space ι} {v : V ι}

namespace Tensor

def Invariant (F : Tensor ι) (A : M ι) : Prop :=
  ∀ ⦃L⦄, F.Lie L → ∀ x, A (L (A x)) = L (A x)

theorem Invariant.conjugate (h : F.Invariant A) (g : G) : F.Invariant (twist g A) := by
  intro L hl x
  have he := h (hl.conjugate g⁻¹) (act g⁻¹ x)
  simpa only [twist_apply,inv_inv,act_inv'] using congrArg (act g) he

namespace Grade

theorem image_null (h : F.Grade P A) (ha : twist cc A = A) (x) :
    F.HermitianNull (A x) := by
  have he : act cc (A x) = A (act cc x) := by rw [← twist_act,ha]
  exact ⟨by rw [← h.pa x,h.part.time],fun y => by rw [he,h.isotropic]⟩

theorem preserves (h : F.Grade P A) (hf : F.Faithful) (hb : F.Grade Q B)
    (hi : F.Invariant A) (x) : A (B (A x)) = B (A x) := by
  have he := hi hb.lie x
  rw [weight_apply,map_sub,map_smul,← h.commute hf hb.part,h.aa,sub_left_inj] at he
  exact smul_right_injective (V ι) (show (3 : K) ≠ 0 by norm_num) he

variable [Fintype ι]

theorem detects (h : F.Grade P A) (he : Extension f F) (hu : f.Axis u)
    (ha : twist cc A = A) (hv : F.HermitianNull v) : A v = P v := by
  obtain ⟨d,-,hd,hp',ha'⟩ := h.descend he (h.part.real he hu) ha
  have hh {x w} (hx : Link x w) (hn : f.Null u x) : A w = P w := by
    apply ((ha' hx).iff (hp' hx)).mp
    rw [Split.block_apply,hu.transverse hd hn,add_zero]
  obtain ⟨x,y,p,q,hx,hy,rfl,h1,h2⟩ := he.null_parts hu hv
  rw [map_add,map_add,map_smul,map_smul,hh hx h1,hh hy h2]

theorem invariant_real (h : F.Grade P A) (he : Extension f F) (hu : f.Axis u)
    (ha : twist cc A = A) (hl : F.Lie L) (hr : twist cc L = L) (x) :
    A (L (A x)) = L (A x) := by
  obtain ⟨d,-,hd,hp',ha'⟩ := h.descend he (h.part.real he hu) ha
  obtain ⟨l,hl'⟩ := Bridge.left hr
  have hs := (he.lie hl').mpr hl
  have hf := he.faithful hu.faithful
  have ht : A.comp (L.comp A) = L.comp A := by
    apply ext_e
    intro i
    have hx := Link.unit i
    have hw := hl' (ha' hx)
    change A (L (A (e i))) = L (A (e i))
    have hp : P (L (A (e i))) = L (A (e i)) := by
      rw [h.part.invariant hf hl,h.pa]
    exact (show A (L (A (e i))) = P (L (A (e i))) from ((ha' hw).iff (hp' hw)).mp
      (by rw [Split.block_apply,hu.transverse hd (hu.preserves hs (hu.top hd _)),add_zero])).trans hp
  exact DFunLike.congr_fun ht x

theorem invariant (h : F.Grade P A) (he : Extension f F) (hu : f.Axis u)
    (ha : twist cc A = A) : F.Invariant A := by
  intro L hl x
  obtain ⟨l,m,h1,h2,h3,h4,rfl⟩ := hl.decompose
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    h.invariant_real he hu ha h1 h3,h.invariant_real he hu ha h2 h4]

end Grade

/-- A primitive real grading, equipped with the intrinsic facts needed
by the finite-orbit proof. -/
structure RealGrade (F : Tensor ι) (P A : M ι) : Prop extends Grade F P A where
  atom : F.Atom P
  real : twist cc A = A

end Tensor
variable [Fintype ι]

theorem Extension.refine (h : Extension f F) (hu : f.Axis u)
    {d : Split ι} (hd : f.Separated d) (ha : d.Alg) (hn : d.block ≠ 0) :
    ∃ P A, F.RealGrade P A ∧ ∃ Q, Bridge d.block Q ∧ Under P Q := by
  obtain ⟨Q,hq⟩ := Bridge.right (hd.factor.alg hu.rat hu.faithful)
  obtain ⟨B,hb⟩ := Bridge.right ha.1
  have hf := h.faithful hu.faithful
  have hg := h.grade hd hq hb
  obtain ⟨P,hp,hs⟩ := hg.part.refine hf (fun hh => hn ((hq.iff Bridge.zero).mpr hh))
  exact ⟨P,P.comp B,⟨hg.restrict hf hp.toFactor hs,hp,by
    rw [twist_comp,hp.real h hu,hb.real]⟩,Q,hq,hs⟩

#print axioms Extension.refine
#print axioms Tensor.Grade.invariant
end CubicMin.Galois
