import CubicSlotTensor

/-! Descent of norm-one actions to the affine real chart. The field
and tensor calculations give the exact real equations tested by the
finite sieve. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι β : Type} {f : Marked ι} {F : Tensor ι} {c : Cover f β}
  {L : Layout ι β} {z : Scalars β} {t : Space β} {g : Op ι}
  [Fintype ι] [Fintype β]

theorem Layout.Equivariant.rational (hz : L.Equivariant z) :
    ∃ g, Bridge g (L.scale z) ∧ RatMap g := by
  obtain ⟨g,hg⟩ := Bridge.left (hz.fixed cc)
  exact ⟨g,hg,hg.rational hz.fixed⟩

namespace Assigned
variable (h : Assigned L F c)
include h

theorem bridge_rest : Bridge c.rest L.rest := by
  intro x v hx j
  rw [Cover.rest_apply,Layout.rest_apply,Pi.sub_apply,Pi.sub_apply,Finset.sum_apply,Finset.sum_apply]
  exact (hx j).sub (Corresponds.sum fun i _ => h.part i hx j)

theorem action (hz : L.NormOne z) (hg : Bridge g (L.scale z))
    (ht : ∀ i, Rel (t i) (z i 0)) (hp : ∀ i, 0 < t i) : c.Action g t := by
  refine ⟨?_,?_,?_,?_,hp,?_,?_,?_⟩
  · intro x
    rw [← unitV_sum x,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,map_smul]
    have hv := Link.unit (ι := ι) i
    rw [((h.ext.time (hg hv)).iff (h.ext.time hv)).mpr (h.time z (e i))]
  · have he : (f.pull g).B = f.B := by
      apply Trilin.ext_units
      intro i j k
      exact ((h.ext.form (hg (Link.unit i)) (hg (Link.unit j)) (hg (Link.unit k))).iff
        (h.ext.form (Link.unit i) (Link.unit j) (Link.unit k))).mpr (h.preserves hz ..)
    exact fun x y w => DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun he x) y) w
  · exact fun x => DFunLike.congr_fun (((hg.comp h.bridge_rest).iff h.bridge_rest).mpr
      (LinearMap.ext (h.fixed_left z))) x
  · exact fun x => DFunLike.congr_fun (((h.bridge_rest.comp hg).iff h.bridge_rest).mpr
      (LinearMap.ext (h.fixed_right z))) x
  · exact fun i x => DFunLike.congr_fun (((hg.comp (h.lead i)).iff
      ((h.lead i).smul (ht i))).mpr (LinearMap.ext (h.apply_left z i 0))) x
  · exact fun i x => DFunLike.congr_fun ((((h.lead i).comp hg).iff
      ((h.lead i).smul (ht i))).mpr (LinearMap.ext (h.apply_right z i 0))) x
  intro i x
  have he : (c.d i).Y = (c.d i).block - (c.d i).A := by rw [Split.block];abel
  have hb : Bridge (c.d i).Y (L.part i - L.slot i 0) := by
    rw [he]; exact (h.part i).sub (h.lead i)
  refine DFunLike.congr_fun (((hg.comp hb).iff (hb.comp hg)).mpr ?_) x
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
    map_sub,h.commutes,h.apply_left,h.apply_right]

end Assigned
#print axioms Assigned.action
end CubicMin.Galois
