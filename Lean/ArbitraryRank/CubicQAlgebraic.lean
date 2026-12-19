import CubicQUnique
import CubicEncoding

/-! An explicit numbering of the real algebraic numbers. Failure to isolate a unique zero in an open interval gives the value zero. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Polynomial
variable {A B C : Zone}

def rat (i : ℕ) : ℚ := (integer i.unpair.1 : ℚ) / (i.unpair.2+1:ℕ)
def ratCode (q : ℚ) : ℕ := Nat.pair (signedCode q.num) (q.den-1)

@[simp] theorem rat_code (q) : rat (ratCode q) = q := by
  simp only [rat,ratCode,Nat.unpair_pair,integer_signedCode,Nat.sub_add_cancel q.den_pos,
    Rat.num_div_den]

def polyOf (z : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (fieldList z).length, Polynomial.C (rat (fieldAt z i)) * X ^ i

def polyCode (p : ℚ[X]) : ℕ :=
  arrayCode fun i : Fin (p.natDegree+1) => ratCode (p.coeff i.val)

@[simp] theorem poly_code (p) : polyOf (polyCode p) = p := by
  have he : (fieldList (polyCode p)).length = p.natDegree+1 := by
    simp only [polyCode,arrayCode,fieldList_encode,List.length_ofFn]
  rw [polyOf,he]
  refine Eq.trans ?_ (as_sum_range_C_mul_X_pow p).symm
  apply Finset.sum_congr rfl
  intro i hi
  have h := fieldAt_array (fun i : Fin (p.natDegree+1) => ratCode (p.coeff i.val))
    ⟨i,Finset.mem_range.mp hi⟩
  change fieldAt (polyCode p) i = ratCode (p.coeff i) at h
  rw [h,rat_code]

def root (c : ℕ) (x : ℝ) :=
  (rat c.unpair.1 : ℝ) < x ∧ x < (rat c.unpair.2.unpair.1 : ℝ) ∧
    aeval x (polyOf c.unpair.2.unpair.2) = 0

def number (c : ℕ) := describe (root c)

theorem number_alg (c : ℕ) : IsAlgebraic ℚ (number c) := by
  unfold number describe
  split
  · rename_i h
    obtain ⟨⟨hl,hr,he⟩,hu⟩ := h.choose_spec
    refine ⟨_,?_,he⟩
    intro hz
    obtain ⟨y,hy,hy'⟩ := exists_between hr
    exact hy.ne' (hu y ⟨hl.trans hy,hy',by rw [hz,map_zero]⟩)
  exact isAlgebraic_zero

theorem isolate (s : Finset ℝ) (x : ℝ) :
    ∃ a b : ℚ, (a : ℝ) < x ∧ x < (b : ℝ) ∧
      ∀ y ∈ s, (a : ℝ) < y → y < (b : ℝ) → y = x := by
  let U := (↑(s.erase x) : Set ℝ)ᶜ
  have ho : IsOpen U := (s.erase x).finite_toSet.isClosed.isOpen_compl
  have hx : x ∈ U := by simp [U]
  obtain ⟨l,r,⟨hl,hr⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hl
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hr
  refine ⟨a,b,ha',hb,fun y hy hl hr => ?_⟩
  by_contra h
  exact he (show y ∈ Set.Ioo l r from ⟨ha.trans hl,hr.trans hb'⟩) (Finset.mem_erase.mpr ⟨h,hy⟩)

theorem number_all {x : ℝ} (h : IsAlgebraic ℚ x) : ∃ c, number c = x := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨l,r,hl,hr,hu⟩ := isolate (p.aroots ℝ).toFinset x
  refine ⟨Nat.pair (ratCode l) (Nat.pair (ratCode r) (polyCode p)),describe_eq ?_⟩
  simp only [UniqueAt,root,Nat.unpair_pair,rat_code,poly_code]
  exact ⟨⟨hl,hr,he⟩,fun y hy => hu y
    (Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp,hy.2.2⟩)) hy.1 hy.2.1⟩

#print axioms poly_code
#print axioms number_alg
#print axioms number_all
end CubicMin.Machine.QE
