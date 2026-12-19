import CubicLogIndependence

/-! Transfer of the real exponential and its limiting comparisons.
The exponential is used for proofs and constants in the sign test.
Variable exponentials will be eliminated by character substitution. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter Hyperreal ArchimedeanClass
variable {x y a : ℝ*} {f : ℕ → ℝ*}

def exponential (x : ℝ*) : ℝ* := x.map Real.exp

theorem exponential_real (r : ℝ) : exponential ↑r = ↑(Real.exp r) := rfl

theorem exponential_ofSeq (u : ℕ → ℝ) :
    exponential (ofSeq u) = ofSeq (fun n => Real.exp (u n)) := rfl

theorem Std.exponential (h : Std x) : Std (CubicMin.exponential x) := by
  rw [← show ↑(stdPart x) = x from h,exponential_real]
  exact Std.real _

theorem Track.exponential (h : Track f x) :
    Track (fun n => CubicMin.exponential (f n)) (CubicMin.exponential x) := by
  refine ⟨fun n => (h.real n).exponential,?_⟩
  rw [← h.val,exponential_ofSeq]
  refine congrArg ofSeq (funext fun n => ?_)
  rw [← show ↑(stdPart (f n)) = f n from h.real n,exponential_real,stdPart_coe,stdPart_coe]

theorem exponential_pos (x : ℝ*) : 0 < exponential x := by
  obtain ⟨u,rfl⟩ := ofSeq_surjective x
  exact ofSeq_lt_ofSeq.mpr (Eventually.of_forall fun n => Real.exp_pos (u n))

theorem exponential_bound (x : ℝ*) : x + 1 ≤ exponential x := by
  obtain ⟨u,rfl⟩ := ofSeq_surjective x
  exact ofSeq_le_ofSeq.mpr (Eventually.of_forall fun n => Real.add_one_le_exp (u n))

theorem exponential_add (x y : ℝ*) :
    exponential (x + y) = exponential x * exponential y := by
  obtain ⟨u,rfl⟩ := ofSeq_surjective x
  obtain ⟨v,rfl⟩ := ofSeq_surjective y
  exact congrArg ofSeq (funext fun n => Real.exp_add (u n) (v n))

theorem exponential_neg (x : ℝ*) : exponential (-x) = (exponential x)⁻¹ := by
  obtain ⟨u,rfl⟩ := ofSeq_surjective x
  exact congrArg ofSeq (funext fun n => Real.exp_neg (u n))

theorem exponential_zero : exponential 0 = 1 := by
  change exponential ↑(0:ℝ) = 1
  rw [exponential_real,Real.exp_zero,coe_one]

theorem exponential_sub (x y : ℝ*) :
    exponential (x-y) = exponential x / exponential y := by
  rw [sub_eq_add_neg,exponential_add,exponential_neg,div_eq_mul_inv]

theorem Huge.exponential (hx : Huge x) : Huge (CubicMin.exponential x) :=
  (hx.add Lim.one).mono (exponential_bound _)

theorem negative_exponential (hx : Huge (-x)) : Tiny (exponential x) := by
  simpa only [exponential_neg,inv_inv] using hx.exponential.inv

theorem tiny_exponential (h : Tiny x) : Near (exponential x) 1 := by
  have h₁ : Near (x+1) 1 := by simpa using h.add Std.one.near
  have h₂ : Near (-x+1) 1 := by simpa using h.neg.add Std.one.near
  have h₃ : Near (-x+1)⁻¹ 1 := by simpa using h₂.inv one_ne_zero
  refine h₁.squeeze h₃ (exponential_bound _) ?_
  have he := inv_anti₀ (h₂.pos zero_lt_one) (exponential_bound _)
  rwa [exponential_neg,inv_inv] at he

theorem Near.exponential (h : Near x a) :
    Near (CubicMin.exponential x) (CubicMin.exponential a) := by
  have he := (tiny_exponential h.tiny).mul h.std.exponential.near
  rwa [← exponential_add,sub_add_cancel,one_mul] at he

#print axioms Near.exponential
end CubicMin
