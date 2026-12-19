import CubicAtoms
import CubicSplitField

/-! A grading over the algebraic numbers, its restriction to smaller
direct summands, and exact descent of real gradings. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois

variable {ι : Type} {F : Tensor ι} {P Q A : M ι} {f : Marked ι} {d : Split ι}

def weight (P A : M ι) : M ι := (3 : K) • A - P

theorem weight_apply (P A : M ι) (x) : weight P A x = (3 : K) • A x - P x := rfl
theorem twist_weight (g : G) (P A : M ι) :
    twist g (weight P A) = weight (twist g P) (twist g A) := by
  rw [weight,twist_sub,twist_smul,map_ofNat]; rfl

namespace Tensor

structure Grade (F : Tensor ι) (P A : M ι) : Prop where
  part : F.Factor P
  aa : ∀ x, A (A x) = A x
  pa : ∀ x, P (A x) = A x
  ap : ∀ x, A (P x) = A x
  lie : F.Lie (weight P A)

namespace Grade

theorem conjugate (h : F.Grade P A) (g : G) : F.Grade (twist g P) (twist g A) := by
  refine ⟨h.part.conjugate g,?_,?_,?_,?_⟩
  · intro x;simp only [twist_apply,act_inv,h.aa]
  · intro x;simp only [twist_apply,act_inv,h.pa]
  · intro x;simp only [twist_apply,act_inv,h.ap]
  · rw [← twist_weight];exact h.lie.conjugate _

theorem commute (h : F.Grade P A) (hf : F.Faithful) (hq : F.Factor Q) (x) :
    Q (A x) = A (Q x) := by
  have he := hq.invariant hf h.lie x
  rw [weight_apply,weight_apply,map_sub,map_smul,hq.commute h.part.toCenter hf,
    sub_left_inj] at he
  exact smul_right_injective (V ι) (show (3 : K) ≠ 0 by norm_num) he

theorem restrict (h : F.Grade P A) (hf : F.Faithful) (hq : F.Factor Q) (hs : Under Q P) :
    F.Grade Q (Q.comp A) := by
  refine ⟨hq,?_,?_,?_,?_⟩
  · intro x; simp only [LinearMap.comp_apply,← h.commute hf hq,h.aa,hq.idem]
  · intro x;exact hq.idem _
  · intro x;simp only [LinearMap.comp_apply,← h.commute hf hq,hq.idem]
  have hw (x) : weight Q (Q.comp A) x = weight P A (Q x) := by
    rw [weight_apply,weight_apply,LinearMap.comp_apply,h.commute hf hq,hs _]
  refine ⟨fun x => by rw [hw,h.lie.1],?_⟩
  intro x y z
  have he := h.lie.2 (Q x) y z
  rw [hq.move x (weight P A y),hq.last x y,hq.invariant hf h.lie,hq.invariant hf h.lie] at he
  rwa [hw,hw,hw]

theorem polar (h : F.Grade P A) (x y z) :
    F.B (A x) y z + F.B x (A y) z + F.B x y (A z) = F.B (P x) y z := by
  have he := h.lie.2 x y z
  simp only [weight_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,← h.part.move,← h.part.last] at he
  linear_combination he / 3

theorem isotropic (h : F.Grade P A) (x y z) : F.B (A x) (A y) z = 0 := by
  have he := h.polar (A x) (A y) z
  have he' := h.polar (A x) (A y) (A z)
  simp only [h.pa,h.aa] at he he'
  linear_combination he - he'/2

theorem nonzero (h : F.Grade P A) (hf : F.Faithful) (hn : P ≠ 0) : A ≠ 0 := by
  intro he
  apply hn
  apply LinearMap.ext;intro x
  apply hf (h.part.time x)
  intro y z
  simpa only [he,LinearMap.zero_apply,map_zero,zero_add] using (h.polar x y z).symm

end Grade
end Tensor

theorem bridge_E (h : Bridge d.block P) (ha : Bridge d.A A) : Bridge d.E (weight P A) := by
  have he : d.E = (3 : ℝ*) • d.A - d.block := by
    apply LinearMap.ext;intro x;funext i
    simp only [Split.E_apply,LinearMap.sub_apply,LinearMap.smul_apply,Split.block_apply,
      Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have h3 : Rel 3 3 := by simpa using Corresponds.nat 3
  rw [he];exact (ha.smul h3).sub h

variable [Fintype ι]

theorem Extension.grade (h : Extension f F) (hd : f.Separated d)
    (hp : Bridge d.block P) (ha : Bridge d.A A) : F.Grade P A := by
  refine ⟨(h.factor hp).mp hd.factor,?_,?_,?_,(h.lie (bridge_E hp ha)).mp hd.symmetry⟩
  · exact fun x => DFunLike.congr_fun (((ha.comp ha).iff ha).mp (LinearMap.ext d.AA)) x
  · exact fun x => DFunLike.congr_fun (((hp.comp ha).iff ha).mp (LinearMap.ext d.blockA)) x
  · exact fun x => DFunLike.congr_fun (((ha.comp hp).iff ha).mp (LinearMap.ext d.Ablock)) x

theorem Tensor.Grade.descend (h : F.Grade P A) (he : Extension f F)
    (hp : twist cc P = P) (ha : twist cc A = A) :
    ∃ d : Split ι, d.Alg ∧ f.Separated d ∧ Bridge d.block P ∧ Bridge d.A A := by
  obtain ⟨p,hp'⟩ := Bridge.left hp
  obtain ⟨a,ha'⟩ := Bridge.left ha
  have pp := ((he.factor hp').mpr h.part).idem
  have aa (x) : a (a x) = a x :=
    DFunLike.congr_fun (((ha'.comp ha').iff ha').mpr (LinearMap.ext h.aa)) x
  have pa (x) : p (a x) = a x :=
    DFunLike.congr_fun (((hp'.comp ha').iff ha').mpr (LinearMap.ext h.pa)) x
  have ap (x) : a (p x) = a x :=
    DFunLike.congr_fun (((ha'.comp hp').iff ha').mpr (LinearMap.ext h.ap)) x
  let d : Split ι := {
    A := a, Y := p-a, AA := aa
    YY := by intro x;simp [pp,aa,pa,ap]
    AY := by intro x;simp [ap,aa]
    YA := by intro x;simp [pa,aa] }
  have hb : Bridge d.block P := by
    have hu : d.block = p := by change a + (p-a) = p;abel
    rw [hu];exact hp'
  exact ⟨d,⟨ha'.alg,(hp'.sub ha').alg⟩,
    ((he.lie (bridge_E hb ha')).mpr h.lie).separated,hb,ha'⟩

#print axioms Tensor.Grade.descend
end CubicMin.Galois
