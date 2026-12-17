import CubicTernaryContactField
namespace CubicTernaryTranslationMatrix
open CubicPolyhedra CubicIntegerJets CubicFieldQuadraticJet CubicEssentialContact
open TernaryAffineDescent TernarySlices
def unitZ (i j : Fin 3) (h : Fin 6) : ℤ := if h=packed i j then 1 else 0
def atom (m : Monomial 3) (l : Fin 3) (h : Fin 6) : ℤ := match m with
  | .cubic i j k => axisZ l i*unitZ j k h+axisZ l j*unitZ i k h+axisZ l k*unitZ i j h
  | _ => 0
def low (m : Monomial 3) (h : Fin 6) : ℤ := match m with
  | .quadratic i j => unitZ i j h
  | _ => 0
def matrix (g : Input 3) (h : Fin 6) (l : Fin 3) := (g.map (fun t => t.1*atom t.2 l h)).sum
def column (g : Input 3) (h : Fin 6) := (g.map (fun t => t.1*low t.2 h)).sum

theorem unit_cast (i j h) : (unitZ i j h:ℚ)=CubicFieldQuadraticJet.pair i j h := by
  by_cases b : h=packed i j <;> simp [unitZ,CubicFieldQuadraticJet.pair,Pi.single_apply,b]

theorem jet_eq (g : Input 3) (w : Weights) (h : Fin 6) :
    jet (objective g) w h=∑ l,(matrix g h l:ℚ)*w l := by
  have term (m : Monomial 3) : termJet m w h=∑ l,(atom m l h:ℚ)*w l := by
    cases m <;> simp [atom,termJet,insertion,Pi.smul_apply,smul_eq_mul,axisZ,ite_mul,Finset.sum_add_distrib,
      add_mul,unit_cast,apply_ite (Int.cast : ℤ → ℚ),mul_comm,mul_add,mul_ite]
  induction g with
  | nil => simp [objective,jet,matrix]
  | cons t g ih =>
    change (t.1:ℚ)*termJet t.2 w h+jet (objective g) w h=∑ l,((t.1*atom t.2 l h+matrix g h l:ℤ):ℚ)*w l
    rw [ih,term]; simp [add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem low_eq (g : Input 3) (h : Fin 6) : (column g h:ℚ)=quadraticCoefficients (objective g) h := by
  induction g with
  | nil => rfl
  | cons t g ih => rcases t with ⟨a,m⟩; cases m <;>
      simp [quadraticCoefficients,objective,column,low,unit_cast,Pi.smul_apply,smul_eq_mul] at ih ⊢ <;> exact ih

theorem heights (g : Input 3) (h : Fin 6) (l : Fin 3) :
    |matrix g h l|≤3*CubicPolarChart.mass g ∧ |column g h|≤CubicPolarChart.mass g := by
  have a (i j k : Fin 3) : |axisZ l i*unitZ j k h|≤1 := by
    simp only [axisZ,unitZ]; split_ifs <;> norm_num
  have am (m : Monomial 3) : |atom m l h|≤3 := by
    cases m with
    | cubic i j k =>
      apply (abs_add_le ..).trans; apply (add_le_add (abs_add_le ..) le_rfl).trans
      linarith only [a i j k,a j i k,a k i j]
    | _ => simp [atom]
  have lm (m : Monomial 3) : |low m h|≤1 := by cases m <;> simp [low,unitZ] <;> split_ifs <;> norm_num
  induction g with
  | nil => simp [matrix,column,CubicPolarChart.mass]
  | cons t g ih =>
    have q := mul_le_mul_of_nonneg_left (am t.2) (abs_nonneg t.1)
    have r := mul_le_mul_of_nonneg_left (lm t.2) (abs_nonneg t.1)
    change |t.1*atom t.2 l h+matrix g h l|≤3*(|t.1|+CubicPolarChart.mass g) ∧
      |t.1*low t.2 h+column g h|≤|t.1|+CubicPolarChart.mass g
    constructor
    · apply (abs_add_le ..).trans; rw [abs_mul]; linarith only [ih.1,q]
    · apply (abs_add_le ..).trans; rw [abs_mul]; linarith only [ih.2,r]
end CubicTernaryTranslationMatrix
