import CubicDeformedBox
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace CubicMomentRows
open CubicDeformedBox Matrix
open scoped BigOperators
variable {n : ℕ}

def bound (n : ℕ) := 4*n+3
abbrev Id (n : ℕ) := {v : Fin n → Fin (bound n+1) // (∑ i,(v i).val) ≤ bound n}
def exp (e : Id n) : Exponent n := fun i => (e.val i).val
def origin (n : ℕ) : Id n := ⟨fun _ => 0,by simp⟩
def deg_le (e : Exponent n) (i : Fin n) : e i ≤ degree e :=
  Finset.single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
def encode (e : Exponent n) : Id n :=
  if h : degree e ≤ bound n then ⟨fun i => ⟨e i,Nat.lt_succ_of_le ((deg_le e i).trans h)⟩,h⟩ else origin n

theorem encode_exp (e : Exponent n) (h : degree e ≤ bound n) : exp (encode e)=e := by rw [encode,dif_pos h]; rfl
theorem degree_exp (e : Id n) : degree (exp e) ≤ bound n := e.property
def axis (i : Fin n) (k : ℕ) : Exponent n := fun j => if i=j then k else 0

theorem degree_add (a b : Exponent n) : degree (a+b)=degree a+degree b := Finset.sum_add_distrib
theorem degree_axis (i : Fin n) (k : ℕ) : degree (axis i k)=k := by simp [degree,axis]
theorem power_add (a b : Exponent n) (x : V n) : power (a+b) x=power a x*power b x := by
  simp [power,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
theorem power_axis (i : Fin n) (k : ℕ) (x : V n) : power (axis i k) x=x i^k := by
  simp [axis,power,apply_ite (fun z : ℕ => _^z)]
def Standard (e : Id n) := ∀ i, exp e i < 5
instance (e : Id n) : Decidable (Standard e) := inferInstanceAs (Decidable (∀ i,exp e i < 5))
theorem standard_bound (e : Id n) (h : Standard e) : degree (exp e) ≤ 4*n := by
  have b (i : Fin n) : exp e i ≤ 4 := Nat.le_of_lt_succ (h i)
  simpa [degree,Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => b i)

def padding (e : Id n) (i : Fin n) : Exponent n := exp e-axis i 5
theorem reconstruct (e : Id n) (i : Fin n) (hi : 5 ≤ exp e i) : padding e i+axis i 5=exp e := by
  funext j; by_cases h : i=j
  · subst j; simp [padding,axis,Nat.sub_add_cancel hi]
  · simp [padding,axis,h]

noncomputable def score (p : Terms n) (F : Exponent n → ℝ) : ℝ :=
  (p.map (fun t => (t.1:ℝ)*F t.2)).sum
def weight (p : Terms n) : ℤ := (p.map (fun t => |t.1|)).sum

theorem weight_nonneg (p : Terms n) : 0 ≤ weight p := by
  induction p with
  | nil => rfl
  | cons t p ih => exact add_nonneg (abs_nonneg _) ih

theorem score_bound (p : Terms n) (F : Exponent n → ℝ) (M : ℝ) (hp : ∀ t∈p,|F t.2|≤M) :
    |score p F| ≤ (weight p:ℝ)*M := by
  induction p with
  | nil => simp [score,weight]
  | cons t p ih =>
    have h := ih (fun s hs => hp s (List.mem_cons_of_mem _ hs))
    calc
      _ ≤ |(t.1:ℝ)*F t.2|+|score p F| := abs_add_le _ _
      _ ≤ |(t.1:ℝ)| * M+(weight p:ℝ)*M := by rw [abs_mul]; gcongr; exact hp t (by simp)
      _ = _ := by simp [weight,add_mul]

theorem derivative_weight (p : Terms n) (i : Fin n) (h : ∀ t∈p,degree t.2 ≤ 3) :
    weight (derivativeTerms p i) ≤ 3*weight p := by
  induction p with
  | nil => simp [weight,derivativeTerms]
  | cons t p ih =>
    have tail := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have le : (t.2 i:ℤ) ≤ 3 := by exact_mod_cast (deg_le t.2 i).trans (h t (by simp))
    by_cases z : t.2 i=0
    · simp only [derivativeTerms,List.flatMap_cons,z,if_true,List.nil_append] at *
      change _ ≤ 3*(|t.1|+weight p)
      linarith [abs_nonneg t.1]
    · have mul := mul_le_mul_of_nonneg_left le (abs_nonneg t.1)
      change weight (_ ++ _) ≤ 3*(|t.1|+weight p)
      simp only [z,if_false,List.singleton_append]
      change |t.1*(t.2 i:ℤ)|+weight (derivativeTerms p i) ≤ _
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      linarith

def unitRow (a : Id n) (j : Id n) : ℤ := if j=a then 1 else 0
def coeffRow (p : Terms n) (idx : Exponent n → Id n) (j : Id n) : ℤ :=
  (p.map (fun t => t.1*unitRow (idx t.2) j)).sum
noncomputable def dot (r : Id n → ℤ) (v : Id n → ℝ) := ∑ j,(r j:ℝ)*v j

theorem dot_unit (a : Id n) (v : Id n → ℝ) : dot (unitRow a) v=v a := by
  simp [dot,unitRow,apply_ite Int.cast,ite_mul]
theorem dot_sub (a b : Id n → ℤ) (v : Id n → ℝ) : dot (a-b) v=dot a v-dot b v := by
  simp [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
theorem dot_coeff (p : Terms n) (idx : Exponent n → Id n) (v : Id n → ℝ) :
    dot (coeffRow p idx) v=score p (fun q => v (idx q)) := by
  induction p with
  | nil => simp [dot,coeffRow,score]
  | cons t p ih =>
    change (∑ j,((t.1*unitRow (idx t.2) j+coeffRow p idx j:ℤ):ℝ)*v j)=_+_
    simp only [Int.cast_add,Int.cast_mul,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [←dot,←dot,dot_unit,ih]; rfl

theorem coeff_abs (p : Terms n) (idx : Exponent n → Id n) (j : Id n) : |coeffRow p idx j| ≤ weight p := by
  induction p with
  | nil => simp [coeffRow,weight]
  | cons t p ih =>
    apply (abs_add_le _ _).trans (add_le_add _ ih)
    simp only [unitRow]; split <;> simp

end CubicMomentRows
