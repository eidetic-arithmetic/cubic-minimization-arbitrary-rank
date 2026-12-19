import CubicSlots

/-! The product condition on three scalars is sufficient for exact
invariance of the marked tensor, including the terms involving time. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open scoped Classical
variable {ι β : Type} {f : Marked ι} {F : Tensor ι}
  {c : Cover f β} {L : Layout ι β} {z : Scalars β} [Fintype β]

def Layout.rest (L : Layout ι β) : M ι := LinearMap.id - ∑ i, L.part i
theorem Layout.rest_apply (L : Layout ι β) (v) : L.rest v = v - ∑ i, L.part i v := by
  simp only [rest,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply]
theorem Layout.all (L : Layout ι β) (v) : L.rest v + ∑ i, L.part i v = v := by
  rw [rest_apply,sub_add_cancel]

namespace Assigned
variable [Fintype ι] (h : Assigned L F c)
include h

theorem rest (v) (i) : L.part i (L.rest v) = 0 := by
  rw [Layout.rest_apply,map_sub,map_sum,Finset.sum_eq_single i]
  · rw [(h.grade i 0).part.idem,sub_self]
  · exact fun j _ hj => h.orth hj.symm _
  · simp

theorem slot_rest (v i j) : L.slot i j (L.rest v) = 0 := by
  rw [← (h.grade i j).ap,h.rest,map_zero]

theorem rest_slot (i j v) : L.rest (L.slot i j v) = 0 := by
  rw [Layout.rest_apply,Finset.sum_eq_single i]
  · rw [(h.grade i j).pa,sub_self]
  · intro k _ hk
    rw [← (h.grade i j).pa,h.orth hk]
  · simp

theorem fixed_left (z : Scalars β) (v) : L.scale z (L.rest v) = L.rest v := by
  simp [Layout.scale_apply,h.slot_rest]

theorem fixed_right (z : Scalars β) (v) : L.rest (L.scale z v) = L.rest v := by
  simp [Layout.scale_apply,h.rest_slot]

theorem commutes (z : Scalars β) (i v) : L.scale z (L.part i v) = L.part i (L.scale z v) := by
  rw [← L.sum,← L.sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => (h.apply_left ..).trans (h.apply_right ..).symm

omit [Fintype β] in
theorem time_slot (i j v) : F.time (L.slot i j v) = 0 :=
  ((congrArg F.time ((h.grade i j).pa v)).symm.trans ((h.grade i 0).part.time _))

theorem time (z : Scalars β) (v) : F.time (L.scale z v) = F.time v := by
  simp [Layout.scale_apply,h.time_slot]

theorem triple (hz : L.NormOne z) (i j k l x y w) :
    F.B (L.slot i j (L.scale z x)) (L.slot i k (L.scale z y)) (L.slot i l (L.scale z w)) =
      F.B (L.slot i j x) (L.slot i k y) (L.slot i l w) := by
  simp only [h.apply_right,map_smul,LinearMap.smul_apply,smul_eq_mul]
  by_cases h1 : j = k
  · rw [← h1,(h.grade i j).isotropic];ring
  by_cases h2 : j = l
  · rw [← h2,F.swap',(h.grade i j).isotropic];ring
  by_cases h3 : k = l
  · rw [← h3,F.swap,F.swap',(h.grade i k).isotropic];ring
  linear_combination F.B (L.slot i j x) (L.slot i k y) (L.slot i l w) * hz.permute i h1 h2 h3

theorem part_form (hz : L.NormOne z) (i x y w) :
    F.B (L.part i (L.scale z x)) (L.scale z y) (L.scale z w) = F.B (L.part i x) y w := by
  rw [(h.grade i 0).part.restrict ((h.grade i 0).part.idem _),
    (h.grade i 0).part.restrict ((h.grade i 0).part.idem x)]
  simp only [← L.sum,map_sum,LinearMap.sum_apply,h.triple hz]

theorem rest_form (x y w) :
    F.B (L.rest x) y w = F.B (L.rest x) (L.rest y) (L.rest w) := by
  have he (y w) : F.B (L.rest x) (L.rest y) w = F.B (L.rest x) y w := by
    rw [Layout.rest_apply _ y,map_sub,LinearMap.sub_apply,map_sum,LinearMap.sum_apply]
    suffices (∑ i, F.B (L.rest x) (L.part i y) w) = 0 by rw [this,sub_zero]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← (h.grade i 0).part.move,h.rest,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]
  rw [he,F.swap' _ _ (L.rest w),he,F.swap']

theorem preserves (hz : L.NormOne z) (x y w) :
    F.B (L.scale z x) (L.scale z y) (L.scale z w) = F.B x y w := by
  have he (x y w) : F.B x y w = F.B (L.rest x) (L.rest y) (L.rest w) +
      ∑ i, F.B (L.part i x) y w := by
    conv_lhs => rw [← L.all x]
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,map_sum,
      LinearMap.sum_apply,LinearMap.sum_apply,h.rest_form]
  rw [he,he x,h.fixed_right,h.fixed_right,h.fixed_right]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => h.part_form hz i x y w)

end Assigned
#print axioms Assigned.preserves
end CubicMin.Galois
