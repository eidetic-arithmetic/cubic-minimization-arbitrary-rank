import CubicJoint
import CubicGradeOrbit

/-! A real grading of a primitive summand is unique. Any second grading
preserves the conjugate ranges. A correction from a joint eigenspace
outside the real slot would strictly increase its already maximal support. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open scoped Classical
variable {ι σ : Type} {F : Tensor ι} {P A B S : M ι} {f : Marked ι} {u : Space ι}

theorem System.rigidity [Fintype σ] {Q : σ → M ι} {L : M ι} (h : System P L Q)
    (i : σ) (ha : ∀ v, Q i (P v) = Q i v) (hp : ∀ v, P (P v) = P v)
    (hb : ∀ v, B (P v) = B v) (hb' : ∀ v, P (B v) = B v)
    (hr : ∀ v, Q i (B v) = B v) (hr' : ∀ v, B (Q i v) = Q i v)
    (hs : ∀ j v, Q j (B (Q j v)) = B (Q j v)) : Q i = B := by
  have he (v) (hv : Joint P Q v) : Q i v = B v := by
    rcases hv.2.2.2 i with h1|h1
    · have hz := hr' v
      rw [h1] at hz
      exact h1.trans hz.symm
    rw [h1]
    symm
    by_contra hn
    have hlt : (support Q v).card < (support Q (B v)).card := by
      apply Finset.card_lt_card
      constructor
      · intro j hj
        have hh := hs j v
        rw [(in_support _ _ _).mp hj] at hh
        exact (in_support _ _ _).mpr hh
      intro hh
      exact hv.2.1 (((in_support _ _ _).mp (hh ((in_support _ _ _).mpr (hr v)))).symm.trans h1)
    have h2 := (h.balance (hb' v) hn).1
    have h3 := hv.2.2.1
    unfold charge at h2 h3
    omega
  have hh (v) (hv : P v = v) : Q i v = B v := by
    have hw := h.span hv
    clear hv
    induction hw using Submodule.span_induction with
    | mem x hx => exact he x hx
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add,map_add,h1,h2]
    | smul _ _ _ h1 => rw [map_smul,map_smul,h1]
  exact LinearMap.ext fun x => (ha x).symm.trans ((hh _ (hp x)).trans (hb x))

variable [Fintype ι]

theorem Tensor.RealGrade.unique (h : F.RealGrade P A) (he : Extension f F) (hu : f.Axis u)
    (hb : F.Grade P B) (hr : twist cc B = B) : A = B := by
  have hs := Fiber.system h he hu h.atom
  have hf := he.faithful hu.faithful
  apply hs.rigidity (Fiber.start P A) h.ap h.part.idem hb.ap hb.pa
  · intro v
    exact (h.detects he hu h.real (hb.image_null hr v)).trans (hb.pa v)
  · intro v
    exact (hb.detects he hu hr (h.image_null h.real v)).trans (h.pa v)
  · intro i
    exact (Fiber.grade i h.toGrade).preserves hf hb (Fiber.invariant i (h.invariant he hu h.real))

def reflection (g : G) : G := g * cc * g⁻¹

theorem reflect_sq (g : G) : reflection g * reflection g = 1 := by
  unfold reflection
  rw [mul_assoc,← mul_assoc g⁻¹,← mul_assoc g⁻¹,inv_mul_cancel,one_mul,← mul_assoc,
    mul_assoc g cc cc,cc_sq,mul_one,mul_inv_cancel]

omit [Fintype ι] in
theorem twist_reflect (g : G) (P : M ι) :
    twist (reflection g) (twist g P) = twist g (twist cc P) := by
  rw [← twist_mul,reflection,inv_mul_cancel_right,twist_mul]

theorem Fiber.center (h : F.RealGrade P A) (he : Extension f F) (hu : f.Axis u)
    {g : G} (hp : twist g P = S) (j : Fiber P A S) :
    twist (reflection g) (Fiber.proj j) = Fiber.proj j ↔ Fiber.proj j = twist g A := by
  constructor
  · intro hj
    have hg := (Fiber.grade j h.toGrade).conjugate g⁻¹
    rw [show twist g⁻¹ S = P from by rw [← hp,twist_inv]] at hg
    have ht : twist cc (twist g⁻¹ (Fiber.proj j)) = twist g⁻¹ (Fiber.proj j) := by
      apply twist_inj g
      rw [twist_inv',← twist_mul,← twist_mul,← reflection,hj]
    exact ((congrArg (twist g) (h.unique he hu hg ht)).trans (twist_inv' g _)).symm
  intro hh
  rw [hh,twist_reflect,h.real]

#print axioms Tensor.RealGrade.unique
end CubicMin.Galois
