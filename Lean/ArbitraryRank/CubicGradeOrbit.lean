import CubicInvariantRange
import CubicWeights

/-! All conjugates of one primitive grading, with duplicates removed.
The sum of their weights is rational and the support induction applies
on each fibre of the map to primitive summands. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open scoped Classical
variable {ι σ : Type} {F : Tensor ι} {P Q S A : M ι} {f : Marked ι} {u : Space ι}

theorem twist_sum (g : G) (s : Finset σ) (a : σ → M ι) :
    twist g (∑ i ∈ s, a i) = ∑ i ∈ s, twist g (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,twist_add,ih,Finset.sum_insert hi]

@[ext] structure Label (P A : M ι) where
  part : M ι
  lead : M ι
  repr : ∃ g : G, twist g P = part ∧ twist g A = lead

namespace Label

instance [Fintype ι] : Finite (Label P A) := by
  let B := Set.range (fun g => twist g P) ×ˢ Set.range (fun g => twist g A)
  have : Finite ↥B := (twist_finite P).prod (twist_finite A)
  let l : Label P A → ↥B := fun i => ⟨(i.part,i.lead),by
    obtain ⟨g,h1,h2⟩ := i.repr
    exact ⟨⟨g,h1⟩,⟨g,h2⟩⟩⟩
  apply Finite.of_injective l
  intro i j h
  exact Label.ext (congrArg (fun b : ↥B => b.val.1) h) (congrArg (fun b : ↥B => b.val.2) h)

instance [Fintype ι] : Fintype (Label P A) := Fintype.ofFinite _

def move (g : G) (i : Label P A) : Label P A where
  part := twist g i.part
  lead := twist g i.lead
  repr := by
    obtain ⟨h,h1,h2⟩ := i.repr
    exact ⟨g*h,by rw [twist_mul,h1],by rw [twist_mul,h2]⟩

@[simp] theorem move_part (g : G) (i : Label P A) : (move g i).part = twist g i.part := rfl
@[simp] theorem move_lead (g : G) (i : Label P A) : (move g i).lead = twist g i.lead := rfl
@[simp] theorem move_one (i : Label P A) : move 1 i = i := by ext <;> rfl
theorem move_mul (g h : G) (i : Label P A) : move (g*h) i = move g (move h i) :=
  Label.ext (twist_mul ..) (twist_mul ..)

def perm (g : G) : Equiv.Perm (Label P A) where
  toFun := move g
  invFun := move g⁻¹
  left_inv i := by rw [← move_mul,inv_mul_cancel,move_one]
  right_inv i := by rw [← move_mul,mul_inv_cancel,move_one]

theorem grade (i : Label P A) (h : F.Grade P A) : F.Grade i.part i.lead := by
  obtain ⟨g,h1,h2⟩ := i.repr
  rw [← h1,← h2]
  exact h.conjugate g

theorem atom (i : Label P A) (h : F.Atom P) : F.Atom i.part := by
  obtain ⟨g,h1,-⟩ := i.repr
  rw [← h1];exact h.conjugate g

theorem invariant (i : Label P A) (h : F.Invariant A) : F.Invariant i.lead := by
  obtain ⟨g,-,h2⟩ := i.repr
  rw [← h2];exact h.conjugate g

variable [Fintype ι]

def total (P A : M ι) : M ι := ∑ i : Label P A, weight i.part i.lead

theorem total_fixed (P A : M ι) (g : G) : twist g (total P A) = total P A := by
  rw [total,twist_sum]
  exact Fintype.sum_equiv (perm g) _ _ fun i => twist_weight g i.part i.lead

theorem total_lie (h : F.Grade P A) : F.Lie (total P A) :=
  Tensor.Lie.sum fun i _ => (i.grade h).lie

end Label

abbrev Fiber (P A S : M ι) := {i : Label P A // i.part = S}

namespace Fiber

def proj (i : Fiber P A S) := i.val.lead

theorem repr (i : Fiber P A S) : ∃ g : G, twist g P = S ∧ twist g A = proj i := by
  obtain ⟨g,h1,h2⟩ := i.val.repr
  exact ⟨g,h1.trans i.property,h2⟩

theorem ext {i j : Fiber P A S} (h : proj i = proj j) : i = j :=
  Subtype.ext (Label.ext (i.property.trans j.property.symm) h)

theorem grade (i : Fiber P A S) (h : F.Grade P A) : F.Grade S (proj i) :=
  (congrArg (fun T => F.Grade T (proj i)) i.property).mp (i.val.grade h)

theorem atom (i : Fiber P A S) (h : F.Atom P) : F.Atom S :=
  (congrArg F.Atom i.property).mp (i.val.atom h)

theorem invariant (i : Fiber P A S) (h : F.Invariant A) : F.Invariant (proj i) :=
  i.val.invariant h

def ofTwist (A : M ι) (g : G) (h : twist g P = S) : Fiber P A S :=
  ⟨⟨_,_,g,h,rfl⟩,rfl⟩

def start (P A : M ι) : Fiber P A P := ofTwist A 1 rfl

variable [Fintype ι]

theorem action (h : F.RealGrade P A) (hs : F.Atom S) (hf : F.Faithful)
    {v : V ι} (hv : S v = v) :
    Label.total P A v = (3 : K) • (∑ i : Fiber P A S, proj i v) -
      (Fintype.card (Fiber P A S) : K) • v := by
  let p := fun i : Label P A => i.part = S
  let b := fun i : Label P A => weight i.part i.lead v
  have hz (i : {i // ¬p i}) : b i.val = 0 := by
    have h0 : i.val.part v = 0 := by
      simpa only [hv] using (i.val.atom h.atom).orthogonal hs hf i.property v
    have h1 := (i.val.grade h.toGrade).ap v
    rw [h0,map_zero] at h1
    unfold b
    rw [weight_apply,h1.symm,h0,smul_zero,sub_zero]
  have he (i : Fiber P A S) : b i.val = (3 : K) • proj i v - v := by
    unfold b;rw [weight_apply,i.property,hv];rfl
  rw [Label.total,LinearMap.sum_apply]
  change ∑ i, b i = _
  rw [← Fintype.sum_subtype_add_sum_subtype p b,
    Finset.sum_eq_zero (fun i _ => hz i),add_zero]
  change ∑ i : Fiber P A S, b i.val = _
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Nat.cast_smul_eq_nsmul,Finset.smul_sum]

theorem system (h : F.RealGrade P A) (he : Extension f F) (hu : f.Axis u) (hs : F.Atom S) :
    System S (Label.total P A) (fun i : Fiber P A S => proj i) := by
  have hf := he.faithful hu.faithful
  exact ⟨fun _ hn _ hv => he.no_weight hu (Label.total_fixed P A) (Label.total_lie h.toGrade) hn hv,
    fun _ hv => action h hs hf hv,fun i => (grade i h.toGrade).pa,
    fun i => (grade i h.toGrade).aa,fun i j =>
      (grade i h.toGrade).preserves hf (grade j h.toGrade) (invariant i (h.invariant he hu h.real))⟩

end Fiber
#print axioms Fiber.system
end CubicMin.Galois
