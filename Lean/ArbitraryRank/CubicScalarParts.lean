import CubicNumberSpace
import Mathlib.Tactic.LinearCombination

/-! Conjugation, decomposition into two real parts, and descent
of operators with real or rational coefficients. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι : Type} {a b : K} {x y : ℝ*} {v w : V ι}

@[simp] theorem inv_cc : cc⁻¹ = cc := rfl
@[simp] theorem cc_sq : cc * cc = 1 := AlgEquiv.ext fun _ => cc_cc _
@[simp] theorem twist_cc (P : M ι) : twist cc (twist cc P) = P := by
  rw [← twist_mul,cc_sq,twist_one]

theorem parts {E : Type} [AddCommGroup E] [Module K E] (c : E → E)
    (ha : ∀ v w, c (v+w) = c v + c w) (hs : ∀ v w, c (v-w) = c v - c w)
    (ht : ∀ t v, c (t • v) = cc t • c v) (hc : ∀ v, c (c v) = v) (v : E) :
    ∃ p q, c p = p ∧ c q = q ∧ v = p + ii • q ∧
      p = (2 : K)⁻¹ • (v+c v) ∧ q = (-(ii * 2⁻¹)) • (v-c v) := by
  refine ⟨_,_,?_,?_,?_,rfl,rfl⟩
  · rw [ht,ha,hc,add_comm (c v),map_inv₀,map_ofNat]
  · rw [ht,hs,hc,map_neg,map_mul,cc_ii,map_inv₀,map_ofNat,neg_mul,neg_neg,
      ← neg_sub v,smul_neg,neg_smul]
  · have he : ii * -(ii * 2⁻¹) = 2⁻¹ := by
      rw [mul_neg,← mul_assoc,← sq,ii_sq,neg_one_mul,neg_neg]
    rw [smul_smul,he,← smul_add,add_add_sub_cancel,← two_smul K,inv_smul_smul₀ (by norm_num)]

theorem vector_parts (v : V ι) :
    ∃ x y p q, Link x p ∧ Link y q ∧ v = p + ii • q := by
  obtain ⟨p,q,hp,hq,hv,-,-⟩ :=
    parts (act (ι := ι) cc) (act_add _) (act_sub _) (act_smul _) act_cc v
  obtain ⟨x,hx⟩ := Link.left hp
  obtain ⟨y,hy⟩ := Link.left hq
  exact ⟨x,y,p,q,hx,hy,hv⟩

theorem cancellation (ha : Rel x a) (hb : Rel y b) (he : a + ii * b = 0) :
    x = 0 ∧ y = 0 := by
  have hc := congrArg cc he
  rw [map_add,map_mul,ha.real,hb.real,cc_ii,neg_mul,map_zero] at hc
  have hb' : b = 0 := by
    apply (mul_eq_zero.mp (show ii*b = 0 from ?_)).resolve_left ii_ne
    linear_combination (he - hc)/2
  rw [hb',mul_zero,add_zero] at he
  exact ⟨ha.zero_iff.mpr he,hb.zero_iff.mpr hb'⟩

def Bridge (P : Op ι) (A : M ι) : Prop :=
  ∀ ⦃x v⦄, Link x v → Link (P x) (A v)

variable {P Q : Op ι} {A B : M ι}

namespace Bridge
theorem zero : Bridge (0 : Op ι) 0 := fun _ _ _ => Link.zero
theorem comp (hp : Bridge P A) (hq : Bridge Q B) : Bridge (P.comp Q) (A.comp B) :=
  fun _ _ hx => hp (hq hx)
theorem add (hp : Bridge P A) (hq : Bridge Q B) : Bridge (P+Q) (A+B) :=
  fun _ _ hx => (hp hx).add (hq hx)
theorem sub (hp : Bridge P A) (hq : Bridge Q B) : Bridge (P-Q) (A-B) :=
  fun _ _ hx => (hp hx).sub (hq hx)
theorem smul (hp : Bridge P A) (ha : Rel x a) : Bridge (x • P) (a • A) :=
  fun _ _ hx => (hp hx).smul ha

theorem alg (h : Bridge P A) : AlgMap P := by
  intro x hx
  obtain ⟨v,hv⟩ := Link.right hx
  exact (h hv).alg

variable [Fintype ι]

theorem real (h : Bridge P A) : twist cc A = A := by
  apply ext_e
  intro i
  rw [twist_apply,act_e]
  exact (h (Link.unit i)).real

theorem iff (hp : Bridge P A) (hq : Bridge Q B) : P = Q ↔ A = B := by
  constructor
  · intro hh
    exact ext_e fun i => ((hp (Link.unit i)).iff (hq (Link.unit i))).mp (by rw [hh])
  · intro hh
    exact MapV.ext_units fun i => ((hp (Link.unit i)).iff (hq (Link.unit i))).mpr (by rw [hh])

theorem of_units (h : ∀ i, Link (P (unitV i)) (A (e i))) : Bridge P A := by
  intro x v hx j
  rw [← unitV_sum x,← e_sum v,map_sum,map_sum,Finset.sum_apply,Finset.sum_apply]
  simp only [map_smul]
  exact Corresponds.sum (fun i _ => ((h i).smul (hx i)) j)

theorem right (h : AlgMap P) : ∃ A, Bridge P A := by
  classical
  choose v hv using fun i => Link.right (h (unitV_alg i))
  let A : M ι := ∑ i, (LinearMap.proj i : Dual ι).smulRight (v i)
  refine ⟨A,of_units fun i => ?_⟩
  have he : A (e i) = v i := by
    simp [A,e,LinearMap.sum_apply,ite_smul]
  rw [he]; exact hv i

theorem left (h : twist cc A = A) : ∃ P, Bridge P A := by
  have he (i : ι) : act cc (A (e i)) = A (e i) := by
    simpa only [twist_apply,act_e] using DFunLike.congr_fun h (e i)
  choose v hv using fun i => Link.left (he i)
  exact ⟨emit v,of_units fun i => by rw [emit_unit];exact hv i⟩

theorem rational (h : Bridge P A) (hf : ∀ g, twist g A = A) : RatMap P := by
  intro x hx i
  have hr : RatL ((coord i).comp P) := by
    intro j
    have he (g : G) : g (A (e j) i) = A (e j) i := by
      have hh := DFunLike.congr_fun (hf g) (e j)
      rw [twist_apply,act_e] at hh
      exact congrFun hh i
    obtain ⟨q,hq⟩ := (fixed_iff _).mp he
    exact ⟨q, ((h (Link.unit j) i).iff (Corresponds.rat q)).mpr hq.symm⟩
  exact hr.eval hx

end Bridge

#print axioms Bridge.rational
end CubicMin.Galois
