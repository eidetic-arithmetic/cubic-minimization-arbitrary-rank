import CubicFactorField
import CubicFieldLie
import CubicHermitian

/-! Summands commute over the algebraic numbers. Hermitian positivity
rules out nonreal summands even before primitive refinement. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι : Type} {F : Tensor ι} {P Q L : M ι} {f : Marked ι} {u : Space ι}

namespace Tensor

structure Center (F : Tensor ι) (P : M ι) : Prop where
  time : ∀ x, F.time (P x) = 0
  move : ∀ x y z, F.B (P x) y z = F.B x (P y) z

structure Factor (F : Tensor ι) (P : M ι) : Prop extends Center F P where
  idem : ∀ x, P (P x) = P x

namespace Center
theorem last (h : F.Center P) (x y z) : F.B (P x) y z = F.B x y (P z) := by
  rw [F.swap',h.move,F.swap' x]

theorem commute (h : F.Center P) (hq : F.Center Q) (hf : F.Faithful) (x) :
    P (Q x) = Q (P x) := by
  apply sub_eq_zero.mp
  apply hf
  · rw [map_sub,h.time,hq.time,sub_self]
  intro y z
  rw [map_sub,LinearMap.sub_apply,LinearMap.sub_apply,h.move,hq.last,
    hq.last (P x),h.move,sub_self]

theorem comp (h : F.Center P) (hq : F.Center Q) (hf : F.Faithful) :
    F.Center (P.comp Q) := by
  refine ⟨fun x => h.time _,fun x y z => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [h.move,hq.move,h.commute hq hf]

theorem sub (h : F.Center P) (hq : F.Center Q) : F.Center (P-Q) := by
  constructor
  · intro x; simp [h.time,hq.time]
  · intro x y z; simp [h.move,hq.move]

theorem bracket (h : F.Center P) (hl : F.Lie L) :
    F.Center (L.comp P - P.comp L) := by
  refine ⟨fun x => by simp [hl.1,h.time],fun x y z => ?_⟩
  have hu := hl.2 (P x) y z
  have hv := hl.2 x (P y) z
  simp only [h.move,LinearMap.sub_apply,LinearMap.comp_apply,map_sub] at hu hv ⊢
  linear_combination hu - hv

end Center

namespace Factor

theorem invariant (h : F.Factor P) (hf : F.Faithful) (hl : F.Lie L) (x) :
    P (L x) = L (P x) := by
  have he (x) := h.commute (h.bracket hl) hf x
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,h.idem] at he
  have hh := he (P x)
  simp only [h.idem,sub_self,eq_comm (a := (0 : V ι)),sub_eq_zero] at hh
  specialize he x
  rw [← hh,sub_self,sub_eq_zero] at he
  exact he.symm

theorem comp (h : F.Factor P) (hq : F.Factor Q) (hf : F.Faithful) :
    F.Factor (P.comp Q) := by
  refine ⟨h.toCenter.comp hq.toCenter hf,fun x => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [hq.commute h.toCenter hf,hq.idem,h.idem]

theorem conjugate (h : F.Factor P) (g : G) : F.Factor (twist g P) := by
  refine ⟨⟨fun x => by rw [twist_apply,F.equiv,h.time,map_zero],?_⟩,?_⟩
  · intro x y z
    obtain ⟨x,rfl⟩ := act_surj g x
    obtain ⟨y,rfl⟩ := act_surj g y
    obtain ⟨z,rfl⟩ := act_surj g z
    rw [twist_act,twist_act,F.stable,F.stable,h.move]
  · intro x;simp only [twist_apply,act_inv,h.idem]

theorem restrict (h : F.Factor P) {v : V ι} (hv : P v = v) (w z) :
    F.B v w z = F.B v (P w) (P z) := by
  rw [← h.move, hv,← h.last,hv]

theorem real [Fintype ι] (h : F.Factor P) (he : Extension f F) (hu : f.Axis u) :
    twist cc P = P := by
  have hf := he.faithful hu.faithful
  let Q := twist cc P
  have hq : F.Factor Q := h.conjugate cc
  let r := fun x => P x - Q (P x)
  have a (x) : P (r x) = r x := by
    unfold r;rw [map_sub,h.commute hq.toCenter hf (P x),h.idem]
  have b (x) : Q (r x) = 0 := by unfold r;rw [map_sub,hq.idem,sub_self]
  have c (x) : F.HermitianNull (r x) := by
    refine ⟨by rw [← a x,h.time],fun z => ?_⟩
    have h1 : P (act cc (r x)) = 0 := by
      have ht := congrArg (act cc) (b x)
      simp only [Q,twist_apply,inv_cc,act_cc,act_zero] at ht
      exact ht
    rw [← a x,h.move,a,h1,map_zero,LinearMap.zero_apply]
  have hh (x) : Q (P x) = P x := by
    apply Eq.symm;apply sub_eq_zero.mp
    apply hf (c x).1
    intro y z
    change F.B (r x) y z = 0
    rw [h.restrict (a x)]
    have ht := he.cross hu (c x) (c y) (h.time z)
    unfold r at ht
    rw [map_sub (F.B _),LinearMap.sub_apply,← hq.move] at ht
    change F.B (r x) (P y) (P z) - F.B (Q (r x)) (P y) (P z) = 0 at ht
    rwa [b,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,sub_zero] at ht
  apply LinearMap.ext
  intro x
  have ht := congrArg (act cc) (hh (act cc x))
  simp only [Q,twist_apply,inv_cc,act_cc] at ht
  exact ht.symm.trans ((h.commute hq.toCenter hf x).trans (hh x))

end Factor
end Tensor

variable [Fintype ι] {A : Op ι}

theorem Extension.factor (h : Extension f F) (hp : Bridge A P) :
    f.Factor A ↔ F.Factor P := by
  have hid : (∀ x, A (A x) = A x) ↔ (∀ x, P (P x) = P x) := by
    have hh := (hp.comp hp).iff hp
    exact ⟨fun he x => DFunLike.congr_fun (hh.mp (LinearMap.ext he)) x,
      fun he x => DFunLike.congr_fun (hh.mpr (LinearMap.ext he)) x⟩
  constructor
  · intro hA
    refine ⟨⟨?_,?_⟩,hid.mp hA.idem⟩
    · intro x
      rw [← e_sum x,map_sum,map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul,map_smul,(h.time (hp (Link.unit i))).zero_iff.mp (hA.time _),smul_zero]
    intro x y z
    let I : M ι := LinearMap.id
    change F.B (P x) (I y) (I z) = F.B (I x) (P y) (I z)
    rw [pull_expand,pull_expand F.B I P I]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => ?_
    have he := ((h.form (hp (Link.unit i)) (Link.unit j) (Link.unit k)).iff
      (h.form (Link.unit i) (hp (Link.unit j)) (Link.unit k))).mp (hA.move ..)
    simp only [I,LinearMap.id_apply,he]
  intro hP
  refine ⟨⟨?_,?_⟩,hid.mpr hP.idem⟩
  · intro x
    rw [← unitV_sum x,map_sum,map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul,map_smul,(h.time (hp (Link.unit i))).zero_iff.mpr (hP.time _),smul_zero]
  apply Marked.move_units
  intro i j k
  exact ((h.form (hp (Link.unit i)) (Link.unit j) (Link.unit k)).iff
      (h.form (Link.unit i) (hp (Link.unit j)) (Link.unit k))).mpr (hP.move ..)

#print axioms Tensor.Factor.real
end CubicMin.Galois
