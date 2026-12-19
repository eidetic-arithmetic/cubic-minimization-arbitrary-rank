import CubicRationalAction
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Algebraic.Integral

/-! One common modulus suffices to make all equivariant scalar actions
integral on the original lattice. The projectors themselves need not
preserve any lattice. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι β : Type} {a b : K} {n : ℤ}

/-- Congruence to one in the algebraic integers. -/
def Congruent (n : ℤ) (a : K) : Prop := ∃ y, IsIntegral ℤ y ∧ a - 1 = (n : K) * y

namespace Congruent
theorem one : Congruent n 1 := ⟨0,isIntegral_zero,by simp⟩

theorem mul (h : Congruent n a) (h' : Congruent n b) : Congruent n (a*b) := by
  obtain ⟨x,hx,h1⟩ := h
  obtain ⟨y,hy,h2⟩ := h'
  have hb : IsIntegral ℤ b := by
    rw [show b = n*y+1 from sub_eq_iff_eq_add.mp h2]
    exact ((isIntegral_intCast n).mul hy).add isIntegral_one
  refine ⟨x*b + y,(hx.mul hb).add hy,?_⟩
  linear_combination b*h1 + h2

theorem prod {s : Finset ι} {z : ι → K} (h : ∀ i ∈ s, Congruent n (z i)) :
    Congruent n (∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty];exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem integral (h : Congruent n a) (hb : IsIntegral ℤ (n • b)) :
    IsIntegral ℤ ((a-1)*b) := by
  obtain ⟨x,hx,h1⟩ := h
  rw [h1,mul_comm _ x,mul_assoc,← zsmul_eq_mul]
  exact hx.mul hb
end Congruent

namespace Layout
variable [Fintype ι] [Fintype β] {g : Op ι} {L : Layout ι β} {z : Scalars β}

def Clears (L : Layout ι β) (n : ℤ) : Prop :=
  ∀ i j a b, IsIntegral ℤ (n • (L.slot i j (e a) b))

theorem modulus (L : Layout ι β) : ∃ n : ℤ, n ≠ 0 ∧ L.Clears n := by
  classical
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have : Algebra.IsAlgebraic ℤ K := Algebra.IsAlgebraic.trans ℤ ℚ K
  let entry := fun x : β × Fin 3 × ι × ι => L.slot x.1 x.2.1 (e x.2.2.1) x.2.2.2
  obtain ⟨n,hn,he⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image entry)
  exact ⟨n,hn,fun i j a b => he _ (Finset.mem_image.mpr
    ⟨(i,j,a,b),Finset.mem_univ _,rfl⟩)⟩

omit [Fintype ι] in
theorem Clears.integral (h : L.Clears n) (hz : ∀ i j, Congruent n (z i j))
    (a b : ι) : IsIntegral ℤ (L.scale z (e a) b) := by
  rw [scale_apply,Pi.add_apply,Finset.sum_apply]
  have he : IsIntegral ℤ (e a b) := by
    unfold e
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  refine he.add (IsIntegral.sum _ fun i _ => ?_)
  rw [Finset.sum_apply]
  exact IsIntegral.sum _ fun j _ => (hz i j).integral (h i j a b)

theorem Clears.lattice (h : L.Clears n) (he : L.Equivariant z)
    (hz : ∀ i j, Congruent n (z i j)) (hg : Bridge g (L.scale z)) : ZMap g := by
  have hr := hg.rational he.fixed
  have hw (a) : ZedV (g (unitV a)) := by
    intro b
    have hh := hg (Link.unit a) b
    obtain ⟨q,hq⟩ := hr (unitV_zed a).rat b
    have hq' := (Corresponds.rat q).right (hq ▸ hh)
    obtain ⟨m,hm⟩ := (h.integral hz a b).mem_range_ratCast_iff.mp ⟨q,hq'⟩
    exact ⟨m,(hh.iff (Corresponds.int m)).mpr hm.symm⟩
  intro x hx
  rw [← unitV_sum x,map_sum]
  exact ZedV.sum fun i _ => by rw [map_smul];exact (hw i).smul (hx i)

end Layout
#print axioms Layout.modulus
#print axioms Layout.Clears.lattice
end CubicMin.Galois
