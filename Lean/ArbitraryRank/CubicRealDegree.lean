import CubicRealSeries

/-! Detecting the specialized degree and terminal signs by a finite
scan of the coefficients. The zero polynomial has natural degree 0. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE.Series
open Polynomial
variable {Γ : Type} {p q : Env Γ → ℝ[X]}

def atMost (a : Series p) (i : ℕ) : Test fun y => (p y).natDegree ≤ i := by
  let l := (Finset.range (a.bound+1)).toList
  have cut (j : ℕ) : Test fun y => i < j → (p y).coeff j = 0 := by
    by_cases h : i < j
    · exact Test.congr (a.coeff j).vanishes fun _ => (imp_iff_right h).symm
    · exact Test.congr Test.yes fun _ => by simp [h]
  refine Test.congr (Test.allList cut l) fun y => ?_
  rw [natDegree_le_iff_coeff_eq_zero]
  refine ⟨fun h j hj => ?_,fun h j _ => h j⟩
  by_cases hb : j ≤ a.bound
  · exact h j (by simpa [l,Nat.lt_succ_iff]) hj
  exact coeff_eq_zero_of_natDegree_lt ((a.degree y).trans_lt (lt_of_not_ge hb))

def exactly (a : Series p) : ∀ i : ℕ, Test fun y => (p y).natDegree = i
  | 0 => Test.congr (a.atMost 0) fun _ => Nat.le_zero
  | i+1 => Test.congr (Test.both (a.atMost (i+1)) (Test.neg (a.atMost i)))
      fun _ => by omega

def select (a : Series p) {f : ℕ → Env Γ → ℝ} (b : ∀ i, Code (f i)) :
    Code fun y => f (p y).natDegree y := by
  refine (Code.sum (Finset.range (a.bound+1)) fun i =>
    (a.exactly i).mul (b i)).congr fun y => ?_
  rw [Finset.sum_eq_single (p y).natDegree]
  · rw [flag_true rfl,one_mul]
  · intro j _ h
    rw [flag_false (Ne.symm h),zero_mul]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (a.degree y)))).elim

def size (a : Series p) : Code fun y => ((p y).natDegree : ℝ) := a.select Code.nat
def lead (a : Series p) : Code fun y => (p y).leadingCoeff := a.select a.coeff
def front (a : Series p) : Code fun y => posEnd (p y) := a.lead.sign
def back (a : Series p) : Code fun y => negEnd (p y) := by
  refine (a.select fun i => ((a.coeff i).mul (Code.one.neg.pow i)).sign).congr
    fun y => ?_
  rw [negEnd,posEnd,leadingCoeff_comp (by simp),leadingCoeff_neg,leadingCoeff_X]
  rfl

def lower (a : Series p) (b : Series q) :
    Test fun y => (p y).natDegree < (q y).natDegree :=
  Test.congr (a.size.lt b.size) fun _ => Nat.cast_lt

def gap (a : Series p) (b : Series q) :
    Code fun y => (((q y).natDegree - (p y).natDegree : ℕ) : ℝ) := by
  refine (Test.branch (b.lower a) Code.zero (b.size.sub a.size)).congr fun y => ?_
  split
  · rename_i h
    rw [Nat.sub_eq_zero_of_le h.le,Nat.cast_zero]
  · rename_i h
    exact (Nat.cast_sub (le_of_not_gt h)).symm

def shift (a : Series p) (b : Series q) :
    Series fun y => X ^ ((q y).natDegree - (p y).natDegree) where
  bound := b.bound
  degree y := by
    rw [natDegree_X_pow]
    exact (Nat.sub_le ..).trans (b.degree y)
  coeff i := by
    refine Code.congr ((a.gap b).eq (Code.nat i)) fun y => ?_
    simp only [flag,coeff_X_pow,Nat.cast_inj,eq_comm]

#print axioms shift
end CubicMin.RealQE.Series
