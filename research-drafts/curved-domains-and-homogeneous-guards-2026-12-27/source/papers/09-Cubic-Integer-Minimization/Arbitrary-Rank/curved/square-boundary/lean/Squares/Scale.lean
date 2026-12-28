import Squares.LatticeCases
import Squares.FreeDegree
import Squares.Lift
import Squares.Relax

/-!
Exact clearing of rational coefficients in the objective, with no increase
in total degree. All thresholds and output statements refer to the input cost.
-/
noncomputable section
namespace Squares.One
open Filter Set

variable {I : Type}

open MvPolynomial in
theorem clear_objective (f : MvPolynomial I ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ p : MvPolynomial I ℤ, p.totalDegree ≤ f.totalDegree ∧
      ∀ z : I → ℤ, (d : ℚ)*eval (castGrid z) f = (eval z p : ℚ) := by
  classical
  obtain ⟨d,hd,v,hv⟩ := common_denominator (fun i : f.support => f.coeff i.val)
  let c := fun i => if h : i ∈ f.support then v ⟨i,h⟩ else 0
  let p := ∑ i ∈ f.support, monomial i (c i)
  refine ⟨d,hd,p,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro i hi
    exact (totalDegree_monomial_le _ _).trans (Finset.le_sup (f := fun u : I →₀ ℕ =>
      u.sum fun _ => id) hi)
  intro z
  conv_lhs => rw [f.as_sum]
  unfold p
  rw [map_sum,Finset.mul_sum,map_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (d : ℚ)*f.coeff i = c i := by
    simpa only [c,dite_eq_left hi,times] using (congrFun hv ⟨i,hi⟩).symm
  rw [eval_monomial,eval_monomial,← mul_assoc,h]
  simp only [Finsupp.prod,Int.cast_mul,Int.cast_prod,Int.cast_pow,castGrid]

namespace RationalCost
open Polynomial
variable (D : Set (I → ℤ)) (g : (I → ℤ) → ℚ)

def Unbounded := ∀ m : ℚ, ∃ z ∈ D, g z < m
def Minimum := ∃ z ∈ D, ∀ v ∈ D, g z ≤ g v
def Coercive := ∀ m : ℚ, {z ∈ D | g z ≤ m}.Finite
def Descent :=
  ∃ v : I → ℤ[X], (∀ n ≥ 0, evalVec n v ∈ D) ∧
    ∀ m : ℚ, ∀ᶠ n in atTop, g (evalVec n v) < m
def Flat :=
  ∃ (v : I → ℤ[X]) (c : ℚ), Function.Injective (fun n => evalVec n v) ∧
    ∀ n ≥ 0, evalVec n v ∈ D ∧ g (evalVec n v) = c

structure Exact : Prop where
  unbounded : Unbounded D g ↔ Descent D g
  attained : D.Nonempty → ¬ Unbounded D g → Minimum D g
  coercive : Coercive D g ↔ ¬ Descent D g ∧ ¬ Flat D g

variable {D g} {f : (I → ℤ) → ℤ} {d : ℚ}

structure Scale (d : ℚ) (g : (I → ℤ) → ℚ) (f : (I → ℤ) → ℤ) : Prop where
  positive : 0 < d
  eq : ∀ x, d*g x = f x

namespace Scale
variable (h : Scale d g f)
include h

theorem strict (v : I → ℤ) (m : ℚ) : g v < m ↔ f v < ⌈d*m⌉ := by
  rw [← mul_lt_mul_iff_right₀ h.positive,h.eq,Int.lt_ceil]

theorem closed (v : I → ℤ) (m : ℚ) : g v ≤ m ↔ f v ≤ ⌊d*m⌋ := by
  rw [← mul_le_mul_iff_right₀ h.positive,h.eq,Int.le_floor]

theorem strict_div (v : I → ℤ) (m : ℤ) : g v < (m : ℚ)/d ↔ f v < m := by
  rw [lt_div_iff₀ h.positive,mul_comm,h.eq,Int.cast_lt]

theorem below (v : I → ℤ) (m : ℤ) : g v ≤ (m : ℚ)/d ↔ f v ≤ m := by
  rw [le_div_iff₀ h.positive,mul_comm,h.eq,Int.cast_le]

theorem unbounded (D : Set (I → ℤ)) : Unbounded D g ↔ Lattice.Unbounded D f := by
  constructor
  · intro low m
    obtain ⟨v,hv,he⟩ := low (m/d)
    exact ⟨v,hv,(h.strict_div _ _).mp he⟩
  intro low m
  obtain ⟨v,hv,he⟩ := low ⌈d*m⌉
  exact ⟨v,hv,(h.strict _ _).mpr he⟩

theorem descent (D : Set (I → ℤ)) : Descent D g ↔ Lattice.Descent D f := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨v,hv,fun m => (he (m/d)).mono fun _ t => (h.strict_div _ _).mp t⟩
  rintro ⟨v,hv,he⟩
  exact ⟨v,hv,fun m => (he ⌈d*m⌉).mono fun _ t => (h.strict _ _).mpr t⟩

theorem flat (D : Set (I → ℤ)) : Flat D g ↔ Lattice.Flat D f := by
  constructor
  · rintro ⟨v,c,hi,he⟩
    refine ⟨v,f (evalVec 0 v),hi,fun n hn => ⟨(he n hn).1,?_⟩⟩
    apply Int.cast_injective (α := ℚ)
    rw [← h.eq,← h.eq,(he n hn).2,(he 0 le_rfl).2]
  rintro ⟨v,c,hi,he⟩
  refine ⟨v,g (evalVec 0 v),hi,fun n hn => ⟨(he n hn).1,?_⟩⟩
  apply mul_left_cancel₀ h.positive.ne'
  rw [h.eq,h.eq,(he n hn).2,(he 0 le_rfl).2]

theorem coercive (D : Set (I → ℤ)) : Coercive D g ↔ Lattice.Coercive D f := by
  constructor
  · intro proper m
    exact (proper ((m : ℚ)/d)).subset (fun v hv => ⟨hv.1,(h.below v m).mpr hv.2⟩)
  intro proper m
  exact (proper ⌊d*m⌋).subset (fun v hv => ⟨hv.1,(h.closed v m).mp hv.2⟩)

theorem exact (ok : Lattice.Resolved D f) : Exact D g := by
  refine ⟨by rw [h.unbounded,h.descent,ok.unbounded_iff],?_,
    by rw [h.coercive,h.descent,h.flat,ok.coercive_iff]⟩
  intro hne hu
  rw [h.unbounded,ok.unbounded_iff] at hu
  obtain ⟨v,hv,hm⟩ := (ok.lower hu).minimum hne
  refine ⟨v,hv,fun w hw => ?_⟩
  rw [← mul_le_mul_iff_right₀ h.positive,h.eq,h.eq,Int.cast_le]
  exact hm w hw

end Scale
end RationalCost
end Squares.One
