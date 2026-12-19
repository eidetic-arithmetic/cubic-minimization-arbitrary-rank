import CubicCanonical
import CubicEquality

/-! From algebraic conjugates of a primitive grading to the finite
family of reflections. Multiple reflections can have the same centre. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois.Fiber
open scoped Classical
open Equiv CubicSupports
variable {ι : Type} {F : Tensor ι} {P A S T : M ι} {f : Marked ι} {u : Space ι}
  {g k : G}

def change (g : G) (he : twist g S = T) : Fiber P A S ≃ Fiber P A T where
  toFun i := ⟨Label.move g i.val,by rw [Label.move_part,i.property,he]⟩
  invFun j := ⟨Label.move g⁻¹ j.val,by rw [Label.move_part,j.property,← he,twist_inv]⟩
  left_inv i := Subtype.ext (show Label.move g⁻¹ (Label.move g i.val) = i.val by
    rw [← Label.move_mul,inv_mul_cancel,Label.move_one])
  right_inv i := Subtype.ext (show Label.move g (Label.move g⁻¹ i.val) = i.val by
    rw [← Label.move_mul,mul_inv_cancel,Label.move_one])

theorem proj_change (g : G) (he : twist g S = T) (i : Fiber P A S) :
    proj (change g he i) = twist g (proj i) := rfl

def Acts (a : Perm (Fiber P A S)) (g : G) : Prop :=
  twist g S = S ∧ ∀ i, proj (a i) = twist g (proj i)

variable {a b : Perm (Fiber P A S)}

theorem Acts.mul (ha : Acts a g) (hb : Acts b k) : Acts (a*b) (g*k) := by
  constructor
  · rw [twist_mul,hb.1,ha.1]
  · intro i;rw [Perm.mul_apply,ha.2,hb.2,twist_mul]

theorem Acts.inv (ha : Acts a g) : Acts a⁻¹ g⁻¹ := by
  constructor
  · exact (congrArg (twist g⁻¹) ha.1.symm).trans (twist_inv g S)
  · intro i
    have he := congrArg (twist g⁻¹) (ha.2 (a⁻¹ i))
    rw [show a (a⁻¹ i) = i from a.apply_symm_apply i,twist_inv] at he
    exact he.symm

def group (P A S : M ι) : Subgroup (Perm (Fiber P A S)) where
  carrier := {a | ∃ g, Acts a g}
  one_mem' := ⟨1,rfl,fun _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g,hg⟩ ⟨k,hk⟩
    exact ⟨_,hg.mul hk⟩
  inv_mem' := by
    rintro _ ⟨g,hg⟩
    exact ⟨_,hg.inv⟩

def Reflects (i : Fiber P A S) (a : Perm (Fiber P A S)) : Prop :=
  ∃ g, twist g P = S ∧ twist g A = proj i ∧ Acts a (reflection g)

theorem Reflects.conjugate {i : Fiber P A S} (ha : Reflects i a) (hb : Acts b k) :
    Reflects (b i) (b*a*b⁻¹) := by
  obtain ⟨g,h1,h2,h3⟩ := ha
  refine ⟨k*g,by rw [twist_mul,h1,hb.1],by rw [twist_mul,h2,hb.2],?_⟩
  have he : reflection (k*g) = k * reflection g * k⁻¹ := by
    simp only [reflection,mul_inv_rev,mul_assoc]
  rw [he];exact (hb.mul h3).mul hb.inv

variable [Fintype ι]

def family (S : M ι) (h : F.RealGrade P A) (he : Extension f F) (hu : f.Axis u) :
    Family (Fiber P A S) where
  group := group P A S
  atCenter := Reflects
  available i := by
    obtain ⟨g,hp,ha⟩ := repr i
    have hs : twist (reflection g) S = S := by
      rw [← hp,twist_reflect,h.part.real he hu]
    exact ⟨change _ hs,g,hp,ha,hs,proj_change _ hs⟩
  inside := by
    rintro i a ⟨g,-,-,hg⟩
    exact ⟨_,hg⟩
  invol := by
    rintro i a ⟨g,-,-,ha⟩ j
    apply ext
    rw [ha.2,ha.2,← twist_mul,reflect_sq,twist_one]
  fixed := by
    rintro i a ⟨g,hp,hg,ha⟩ j
    constructor
    · intro hh
      apply ext
      exact ((center h he hu hp j).mp ((ha.2 j).symm.trans (congrArg proj hh))).trans hg
    · intro hh
      apply ext
      rw [ha.2,(center h he hu hp j).mpr ((congrArg proj hh).trans hg.symm),hh]
  conjugate := by
    rintro i a ha b ⟨k,hk⟩
    exact Reflects.conjugate ha hk

#print axioms family
end CubicMin.Galois.Fiber
