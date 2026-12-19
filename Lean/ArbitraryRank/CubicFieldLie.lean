import CubicFieldTensor
import CubicNoSplit

/-! The infinitesimal equations over algebraic numbers. A sum of
conjugates fixed by every automorphism has no nonzero rational weight. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι σ : Type} {F : Tensor ι} {P Q : M ι} {x v : V ι}
namespace Tensor

def Lie (F : Tensor ι) (P : M ι) : Prop :=
  (∀ x, F.time (P x) = 0) ∧
    ∀ x y z, F.B (P x) y z + F.B x (P y) z + F.B x y (P z) = 0

namespace Lie

theorem zero : F.Lie 0 := by simp [Lie]

theorem add (h : F.Lie P) (h' : F.Lie Q) : F.Lie (P+Q) := by
  refine ⟨fun x => by simp [h.1,h'.1],fun x y z => ?_⟩
  simp only [LinearMap.add_apply,map_add]
  linear_combination h.2 x y z + h'.2 x y z

theorem sub (h : F.Lie P) (h' : F.Lie Q) : F.Lie (P-Q) := by
  refine ⟨fun x => by simp [h.1,h'.1],fun x y z => ?_⟩
  simp only [LinearMap.sub_apply,map_sub]
  linear_combination h.2 x y z - h'.2 x y z

theorem smul (h : F.Lie P) (a : K) : F.Lie (a • P) := by
  refine ⟨fun x => by simp [h.1],fun x y z => ?_⟩
  simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,← mul_add,h.2,mul_zero]

theorem sum {s : Finset σ} {A : σ → M ι} (h : ∀ i ∈ s, F.Lie (A i)) :
    F.Lie (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (F := F))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem conjugate (h : F.Lie P) (g : G) : F.Lie (twist g P) := by
  constructor
  · intro x;rw [twist_apply,F.equiv,h.1,map_zero]
  intro x y z
  obtain ⟨x,rfl⟩ := act_surj g x
  obtain ⟨y,rfl⟩ := act_surj g y
  obtain ⟨z,rfl⟩ := act_surj g z
  simp only [twist_act,F.stable,← map_add,h.2,map_zero]

theorem decompose (h : F.Lie P) :
    ∃ A B, F.Lie A ∧ F.Lie B ∧ twist cc A = A ∧ twist cc B = B ∧ P = A + ii • B := by
  obtain ⟨A,B,ha,hb,he,h1,h2⟩ := parts (twist (ι := ι) cc)
    (twist_add _) (twist_sub _) (twist_smul _) twist_cc P
  exact ⟨A,B,by rw [h1];exact (h.add (h.conjugate cc)).smul _,
    by rw [h2];exact (h.sub (h.conjugate cc)).smul _,ha,hb,he⟩

theorem of_basis [Fintype ι] (ht : ∀ i, F.time (P (e i)) = 0)
    (hb : ∀ i j k, F.B (P (e i)) (e j) (e k) + F.B (e i) (P (e j)) (e k) +
      F.B (e i) (e j) (P (e k)) = 0) : F.Lie P := by
  constructor
  · intro x
    rw [← e_sum x,map_sum,map_sum]
    simp only [map_smul,ht,smul_zero,Finset.sum_const_zero]
  intro x y z
  let I : M ι := LinearMap.id
  change F.B (P x) (I y) (I z) + F.B (I x) (P y) (I z) + F.B (I x) (I y) (P z) = 0
  rw [pull_expand F.B P I I x y z,pull_expand F.B I P I x y z,pull_expand F.B I I P x y z]
  simp only [← Finset.sum_add_distrib,← mul_add,I,LinearMap.id_apply,hb,mul_zero,Finset.sum_const_zero]

end Lie
end Tensor

variable [Fintype ι] {f : Marked ι} {u : Space ι} {L : Op ι}

theorem Extension.lie (h : Extension f F) (hp : Bridge L P) :
    f.Symmetry L ↔ F.Lie P := by
  constructor
  · intro hl
    refine Tensor.Lie.of_basis (fun i => (h.time (hp (Link.unit i))).zero_iff.mp (hl.1 _)) ?_
    intro i j k
    have hi := Link.unit i
    have hj := Link.unit j
    have hk := Link.unit k
    exact (((h.form (hp hi) hj hk).add (h.form hi (hp hj) hk)).add
      (h.form hi hj (hp hk))).zero_iff.mp (hl.2 _ _ _)
  intro hl
  refine ⟨?_,Trilin.vanish fun i j k => ?_⟩
  · intro x
    rw [← unitV_sum x,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,map_smul,(h.time (hp (Link.unit i))).zero_iff.mpr (hl.1 _),smul_zero]
  · have hi := Link.unit i
    have hj := Link.unit j
    have hk := Link.unit k
    exact (((h.form (hp hi) hj hk).add (h.form hi (hp hj) hk)).add
      (h.form hi hj (hp hk))).zero_iff.mpr (hl.2 _ _ _)

theorem Extension.no_weight (h : Extension f F) (hu : f.Axis u)
    (hr : ∀ g : G, twist g P = P) (hl : F.Lie P) {n : ℤ} (hn : n ≠ 0)
    (he : P v = (n : K) • v) : v = 0 := by
  obtain ⟨L,hL⟩ := Bridge.left (hr cc)
  have hh {x : Space ι} {w : V ι} (hw : Link x w) (he : P w = (n : K) • w) : w = 0 := by
    apply hw.zero_iff.mp
    exact hu.nonsingular (hL.rational hr) ((h.lie hL).mpr hl) (Zed.rat ⟨n,rfl⟩)
      (Int.cast_ne_zero.mpr hn) (((hL hw).iff (hw.smul (Corresponds.int n))).mpr he)
  have he' : P (act cc v) = (n : K) • act cc v := by
    calc
      _ = twist cc P (act cc v) := by rw [hr]
      _ = _ := by rw [twist_act,he,act_smul,map_intCast]
  obtain ⟨x,hx⟩ := Link.left (v := v+act cc v) (by rw [act_add,act_cc,add_comm])
  obtain ⟨y,hy⟩ := Link.left (v := ii • (v-act cc v))
    (by rw [act_smul,cc_ii,act_sub,act_cc,← neg_sub v,neg_smul,smul_neg,neg_neg])
  have h1 := hh hx (by rw [map_add,he,he',smul_add])
  have h2 := hh hy (by rw [map_smul,map_sub,he,he',← smul_sub,smul_comm])
  have heq := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left ii_ne)
  rw [← heq,← two_smul K] at h1
  exact (smul_eq_zero.mp h1).resolve_left (by norm_num)

#print axioms Extension.no_weight
end CubicMin.Galois
