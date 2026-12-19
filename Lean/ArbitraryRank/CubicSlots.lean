import CubicLayout

/-! The coefficient field and the linear action. Equivariance is
defined for an array of numbers independently of the marked tensor.
Each norm-one array gives a rational endomorphism. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open scoped Classical
variable {ι β : Type} {f : Marked ι} {F : Tensor ι}
  {c : Cover f β} {L : Layout ι β}

abbrev Scalars (β : Type) := β → Fin 3 → K

namespace Layout

def Equivariant (L : Layout ι β) (z : Scalars β) : Prop :=
  ∀ (g : G) i j k l, twist g (L.part i) = L.part k → twist g (L.slot i j) = L.slot k l →
    g (z i j) = z k l

structure NormOne (L : Layout ι β) (z : Scalars β) : Prop where
  equiv : L.Equivariant z
  prod : ∀ i, z i 0 * z i 1 * z i 2 = 1

variable [Fintype β] {z : Scalars β}

def scale (L : Layout ι β) (z : Scalars β) : M ι :=
  LinearMap.id + ∑ i, ∑ j, (z i j - 1) • L.slot i j

theorem scale_apply (L : Layout ι β) (z : Scalars β) (v) :
    L.scale z v = v + ∑ i, ∑ j, (z i j - 1) • L.slot i j v := by
  simp only [scale,LinearMap.add_apply,LinearMap.id_apply,LinearMap.sum_apply,LinearMap.smul_apply]

theorem perm (L : Layout ι β) (g : G) :
    ∃ p : Equiv.Perm β, ∀ i, twist g (L.part i) = L.part (p i) ∧
      ∃ q : Equiv.Perm (Fin 3), ∀ j, twist g (L.slot i j) = L.slot (p i) (q j) := by
  choose p hp hk using L.stable g
  have hi : Function.Injective p := by
    intro i j h
    apply L.distinct
    apply twist_inj g
    rw [hp,h,hp]
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),fun i => ⟨hp i,?_⟩⟩
  choose q hq using hk i
  have hj : Function.Injective q := by
    intro j k h
    apply L.separate i
    apply twist_inj g
    rw [hq,hq,h]
  exact ⟨Equiv.ofBijective q (Finite.injective_iff_bijective.mp hj),hq⟩

theorem Equivariant.fixed (h : L.Equivariant z) (g : G) : twist g (L.scale z) = L.scale z := by
  obtain ⟨p,hp⟩ := L.perm g
  have he : twist g (LinearMap.id : M ι) = LinearMap.id :=
    LinearMap.ext fun _ => act_inv' _ _
  rw [scale,twist_add,he,twist_sum]
  refine congrArg (LinearMap.id + ·) (Fintype.sum_equiv p _ _ fun i => ?_)
  obtain ⟨hi,q,hq⟩ := hp i
  rw [twist_sum]
  refine Fintype.sum_equiv q _ _ fun j => ?_
  rw [twist_smul,map_sub,map_one,hq,h g _ _ _ _ hi (hq j)]

omit [Fintype β] in
theorem NormOne.permute (h : L.NormOne z) (i) {j k l : Fin 3}
    (h1 : j ≠ k) (h2 : j ≠ l) (h3 : k ≠ l) : z i j * z i k * z i l = 1 := by
  have he : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (a=0 ∧ b=1 ∧ c=2) ∨ (a=0 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=0 ∧ c=2) ∨
      (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=0) := by decide
  rw [← h.prod i]
  rcases he j k l h1 h2 h3 with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> ring

end Layout

namespace Assigned
variable [Fintype ι] (h : Assigned L F c)
include h

theorem orth {i k} (hne : i ≠ k) (v) : L.part i (L.part k v) = 0 := by
  have he := (((h.part i).comp (h.part k)).iff Bridge.zero).mp (LinearMap.ext (c.orth hne))
  exact DFunLike.congr_fun he v

theorem mixed {i k} (hne : i ≠ k) (j l v) : L.slot i j (L.slot k l v) = 0 := by
  rw [← (h.grade i j).ap,← (h.grade k l).pa v,h.orth hne,map_zero]

variable [Fintype β]

theorem apply_left (z : Scalars β) (i j v) :
    L.scale z (L.slot i j v) = z i j • L.slot i j v := by
  rw [Layout.scale_apply,Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [(h.grade i j).aa,sub_smul,one_smul,add_sub_cancel]
    · intro k _ hk;rw [L.orth i hk,smul_zero]
    · simp
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ => by rw [h.mixed hk,smul_zero]
  · simp

theorem apply_right (z : Scalars β) (i j v) :
    L.slot i j (L.scale z v) = z i j • L.slot i j v := by
  rw [Layout.scale_apply,map_add,map_sum,Finset.sum_eq_single i]
  · rw [map_sum,Finset.sum_eq_single j]
    · rw [map_smul,(h.grade i j).aa,sub_smul,one_smul,add_sub_cancel]
    · intro k _ hk;rw [map_smul,L.orth i hk.symm,smul_zero]
    · simp
  · intro k _ hk
    rw [map_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [map_smul,h.mixed hk.symm,smul_zero]
  · simp

end Assigned
#print axioms Layout.Equivariant.fixed
#print axioms Assigned.apply_right
end CubicMin.Galois
