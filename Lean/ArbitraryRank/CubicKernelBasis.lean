import CubicSlice
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Slicing an integral affine lattice by a single level of an integral
form. The new columns span its real kernel and give every integral
vector in that kernel with integral coordinates. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Module
variable {k m : ℕ} {l : Form (Fin k)} {N : MapV (Fin m) (Fin k)}

def intKer (l : Form (Fin k)) : Submodule ℤ (Vec k) where
  carrier := {x | l (zvec x) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change l (zvec x) = 0 at hx
    change l (zvec y) = 0 at hy
    change l (zvec (x + y)) = 0
    rw [zvec_add,map_add,hx,hy,add_zero]
  smul_mem' := by
    intro r x hx
    change l (zvec x) = 0 at hx
    change l (zvec (r • x)) = 0
    have e : zvec (r • x) = (r : ℝ*) • zvec x := by
      funext i; simp [zvec]
    rw [e,map_smul,hx,smul_zero]

namespace KernelBasis
variable (b : Basis (Fin m) ℤ (intKer l))

def columns : MapV (Fin m) (Fin k) := emit fun j => zvec (b j).val

theorem integral : ZMap (columns b) := zmap_emit fun _ => zvec_zed _

theorem image (x : Vec m) :
    columns b (zvec x) = zvec (b.equivFun.symm x).val := by
  funext i
  rw [columns,emit_apply,Finset.sum_apply,Basis.equivFun_symm_apply,Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower,zvec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Int.cast_sum,Int.cast_mul]

theorem surj_int {v : Space (Fin k)} (hv : ZedV v) (he : l v = 0) :
    ∃ x, ZedV x ∧ columns b x = v := by
  obtain ⟨a,rfl⟩ := hv.exact
  let u : intKer l := ⟨a,he⟩
  refine ⟨_,zvec_zed (b.equivFun u),?_⟩
  rw [image,LinearEquiv.symm_apply_apply]

theorem inj : Function.Injective (columns b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  obtain ⟨v,hv,hn',he⟩ := clear_relations hn
  have hv0 : columns b v = 0 := funext fun j =>
    he ((integral b).row j).rat (congrFun hx j)
  obtain ⟨a,rfl⟩ := hv.exact
  rw [image] at hv0
  have hz : b.equivFun.symm a = 0 := Subtype.ext (zvec_injective (hv0.trans zvec_zero.symm))
  have ha : a = 0 := b.equivFun.symm.injective (hz.trans (map_zero _).symm)
  exact hn' (by rw [ha,zvec_zero])

theorem maps (x) : l (columns b x) = 0 := by
  rw [columns,emit_apply,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul,show l (zvec (b i).val) = 0 from (b i).property,smul_zero]

theorem primitive : Primitive (columns b) := by
  intro x hx
  obtain ⟨a,ha,he⟩ := surj_int b hx (maps b x)
  exact inj b he ▸ ha

include b in
theorem size (hl : l ≠ 0) : m < k := by
  have he := LinearMap.finrank_le_finrank_of_injective (inj b)
  simp only [Space,finrank_pi,Fintype.card_fin] at he
  refine he.lt_of_ne ?_
  intro hh
  subst m
  apply hl
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := LinearMap.surjective_of_injective (inj b) x
  exact maps b a

theorem onto (hl : IntL l) (hn : l ≠ 0) (x) (hx : l x = 0) :
    ∃ v, columns b v = x := by
  have hh : ∃ j, l (unitV j) ≠ 0 := by
    by_contra! he
    apply hn
    apply LinearMap.ext
    intro x
    simp [Form.expand l x,he]
  obtain ⟨j,hj⟩ := hh
  let a := l (unitV j)
  let V := LinearMap.range (columns b)
  change x ∈ V
  apply (V.smul_mem_iff hj).mp
  let u := fun i => a • unitV i - l (unitV i) • unitV j
  have hu (i) : u i ∈ V := by
    have hh := ((unitV_zed i).smul (hl j)).sub ((unitV_zed j).smul (hl i))
    have hz : l (u i) = 0 := by simp [u,a,mul_comm]
    obtain ⟨v,-,he⟩ := surj_int b hh hz
    exact ⟨v,he⟩
  have hrep : ∑ i, x i • u i = a • x := by
    simp only [u,smul_sub,smul_comm (x _) a,smul_smul,Finset.sum_sub_distrib,
      unitV_sum,← Finset.sum_smul,← Form.expand,hx,zero_smul,sub_zero]
    rfl
  exact hrep ▸ V.sum_mem (fun i _ => V.smul_mem (x i) (hu i))

end KernelBasis

theorem int_kernel_basis (hl : IntL l) (hn : l ≠ 0) :
    ∃ m < k, ∃ N : MapV (Fin m) (Fin k), ZMap N ∧ Function.Injective N ∧ Primitive N ∧
      ∀ x, l x = 0 → ∃ v, N v = x := by
  obtain ⟨m,b⟩ := (intKer l).basisOfPid (Pi.basisFun ℤ (Fin k))
  exact ⟨m,KernelBasis.size b hn,_,KernelBasis.integral b,KernelBasis.inj b,
    KernelBasis.primitive b,KernelBasis.onto b hl hn⟩

#print axioms int_kernel_basis
end CubicMin
