import Squares.Guard

/-!
A single rational price detects the kernel of any form of rank at most
one. Two cyclic image arguments then produce the base and height axes.
-/
noncomputable section
namespace Squares.One.Guard
open Set Squares.One.Lattice

variable {I : Type} [Fintype I] {Q : Guard I}

theorem one_price (h : Module.finrank ℚ Q.A.range ≤ 1) :
    ∃ X : Charge I, ∀ z, X z = 0 ↔ Q.image z = 0 := by
  obtain ⟨ℓ,gen⟩ := finrank_le_one_iff.mp h
  refine ⟨restrict ℓ,fun z => ?_⟩
  change ℓ.val (castGrid z) = 0 ↔ Q.A (castGrid z) = 0
  constructor
  · intro hz
    apply LinearMap.ext
    intro v
    obtain ⟨c,hc⟩ := gen ⟨Q.A v,v,rfl⟩
    have he : c • ℓ.val = Q.A v := congrArg Subtype.val hc
    rw [Q.sym,← he,LinearMap.smul_apply,hz,smul_zero,LinearMap.zero_apply]
  intro hz
  obtain ⟨v,hv⟩ := ℓ.property
  rw [← hv,Q.sym,hz,LinearMap.zero_apply]

theorem integer_drift (h : ¬ Q.Static) : ∃ z, Q.image z = 0 ∧ restrict Q.b z ≠ 0 := by
  unfold Static at h
  push Not at h
  obtain ⟨v,hv,hb⟩ := h
  obtain ⟨d,hd,z,hz⟩ := common_denominator v
  change castGrid z = (d : ℚ) • v at hz
  refine ⟨z,?_⟩
  change Q.A (castGrid z) = 0 ∧ Q.b (castGrid z) ≠ 0
  rw [hz,map_smul,map_smul,hv,smul_zero,smul_eq_mul]
  exact ⟨rfl,mul_ne_zero (by positivity) hb⟩

theorem zero_image (h : ∀ z, Q.image z = 0) {f : MvPolynomial I ℤ}
    (hf : f.totalDegree ≤ 3) (bd : Bool) :
    Resolved (Q.region bd) (fun z => MvPolynomial.eval z f) := by
  have he (z) : Q.val (castGrid z) = restrict Q.b z + Q.c := by
    have eq : Q.A (castGrid z) = 0 := h z
    simp only [val,eq,LinearMap.zero_apply,zero_add]
    rfl
  simp only [region,he]
  exact affine hf _ _ _

omit [Fintype I] in
theorem cast_multiple (z : I → ℤ) (k : ℤ) :
    castGrid (k • z) = (k : ℚ) • castGrid z := by
  funext i
  simp only [castGrid,Pi.smul_apply,smul_eq_mul,Int.cast_mul]

omit [Fintype I] in
theorem coordinate {X : Charge I} (hx : ∀ z, X z = 0 ↔ Q.image z = 0)
    {z p : I → ℤ} {x : ℤ} (he : X z = (x : ℚ)*X p) :
    Q.A (castGrid z) = (x : ℚ) • Q.A (castGrid p) := by
  have hz : X (z-x • p) = 0 := by rw [map_sub,map_smul,he,zsmul_eq_mul,sub_self]
  have hy := (hx _).mp hz
  rw [map_sub,sub_eq_zero] at hy
  change Q.A (castGrid z) = Q.A (castGrid (x • p)) at hy
  rwa [cast_multiple,map_smul] at hy

omit [Fintype I] in
theorem square_value {X : Charge I} (hx : ∀ z, X z = 0 ↔ Q.image z = 0)
    {z p : I → ℤ} {x : ℤ} (he : X z = (x : ℚ)*X p) :
    Q.val (castGrid z) = Q.A (castGrid p) (castGrid p)*(x : ℚ)^2 + restrict Q.b z + Q.c := by
  have hp := coordinate hx he
  change Q.A (castGrid z) (castGrid z) + Q.b (castGrid z) + Q.c =
    _ + Q.b (castGrid z) + _
  rw [hp,LinearMap.smul_apply,Q.sym (castGrid p) (castGrid z),hp,LinearMap.smul_apply]
  simp only [smul_eq_mul]
  ring

end Squares.One.Guard
