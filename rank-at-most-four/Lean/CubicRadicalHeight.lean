import CubicShortConeDirection
import CubicBoundedRadical
import CubicHyperplaneConjugacy
namespace CubicRadicalHeight
open CubicPolyhedra CubicIntegerJets CubicRadicalKernel CubicShortKernel RationalProjection TernarySlices
open CubicIntegerDifference CubicConcaveDirection
variable {n : ℕ}

theorem coefficients (f : Input n) (i j k : Fin n) :
    (coeff f i j k:ℚ)=row (objective f) i j k := by
  rw [CubicBoundedRadical.entry]; simp [coeff,eight,CubicBoundedRadical.ratEight,correct_eval]

theorem matrix_eq (f : Input n) (v : Point n) : (∀ i j,pair (coeff f i j) v=0) ↔ InKernel (objective f) (rational v) := by
  have e (i j) : (pair (coeff f i j) v:ℚ)=dot (row (objective f) i j) (rational v) := by simp [CubicShortKernel.pair,dot,rational,coefficients]
  constructor <;> intro h i j
  · rw [←e,h]; simp
  · have z := (e i j).trans (h i j); exact_mod_cast z

theorem entries (f : Input n) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S) (i j k : Fin n) :
    |coeff f i j k|≤(2:ℤ)^(S+9) := by
  let u := axisZ i; let v := axisZ j; let w := axisZ k
  have small (a b c l : Fin n) : |(axisZ a+axisZ b+axisZ c) l|≤4 ∧ |(axisZ a+axisZ b) l|≤4 ∧ |axisZ a l|≤4 := by
    simp only [axisZ,Pi.add_apply]; split_ifs <;> norm_num
  have B (x : Point n) (h : ∀ i,|x i|≤4) : |evalZ f x|≤64*(2:ℤ)^S :=
    (CubicConcaveDirection.eval_bound f x 2 h).trans (mul_le_mul_of_nonneg_left m (by decide))
  have D {a b c : ℤ} (h : |a|≤c) (k : |b|≤c) : |a-b|≤c+c := (abs_sub ..).trans (add_le_add h k)
  apply (D (D (D (B (u+v+w) (fun l => (small i j k l).1)) (B (u+v) (fun l => (small i j j l).2.1)))
    (D (B (u+w) (fun l => (small i k k l).2.1)) (B u (fun l => (small i i i l).2.2))))
    (D (D (B (v+w) (fun l => (small j k k l).2.1)) (B v (fun l => (small j j j l).2.2)))
       (D (B w (fun l => (small k k k l).2.2)) (B 0 (by simp))))).trans_eq
  rw [pow_add]; ring

def rayBits (S : ℕ) := 72*(S+10)

theorem small (f : Input n) (r : n≤4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (rad : ∃ v : Point n,v≠0 ∧ InKernel (objective f) (rational v)) :
    ∃ v : Point n,(∃ i,0<v i) ∧ InKernel (objective f) (rational v) ∧ ∀ i,|v i|≤(2:ℤ)^rayBits S := by
  obtain ⟨z,nz,ker⟩ := rad
  obtain ⟨v,ne,h,size⟩ := bounded (fun t : Fin n × Fin n => coeff f t.1 t.2) (S+9)
    (fun t => entries f S m t.1 t.2) ⟨z,nz,fun t => (matrix_eq f z).mpr ker t.1 t.2⟩
  have all : ∀ i j,pair (coeff f i j) v=0 := fun i j => h (i,j)
  have nsize : CubicShortKernel.width n≤72 := by interval_cases n <;> decide
  have b (i) := (size i).trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (Nat.mul_le_mul_right (S+10) nsize))
  by_cases p : ∃ i,0<v i
  · exact ⟨v,p,(matrix_eq f v).mp all,b⟩
  · push_neg at p
    obtain ⟨i,neq⟩ : ∃ i,v i≠0 := by by_contra! no; exact ne (funext no)
    refine ⟨-v,⟨i,by change 0 < -v i; have := p i; omega⟩,(matrix_eq f _).mp ?_,fun j => by simpa using b j⟩
    intro i j; change (∑ l, coeff f i j l * -v l)=0
    simp only [mul_neg,Finset.sum_neg_distrib,show (∑ l,coeff f i j l*v l)=0 from all i j,neg_zero]

attribute [local irreducible] CubicBoundedRadical.find RankThreeMinimum.solve
set_option maxRecDepth 10000 in
theorem geom (f : Input 4) (irr : Irreducible (CubicSingularJoins.leading (objective f) : CubicSingularJoins.Poly 4 ℚ))
    (red : ¬Irreducible (CubicSingularJoins.leading (objective f) : CubicSingularJoins.Poly 4 ℂ)) :
    ∃ v : Point 4,v≠0 ∧ InKernel (objective f) (rational v) := by
  obtain ⟨a,h⟩ := CubicHyperplaneConjugacy.geometric_radical (objective f) irr red
  have spec := CubicBoundedRadical.characterization (objective f)
  cases e : CubicBoundedRadical.find (objective f) with
  | none => simp [CubicBoundedRadical.four,e] at h
  | some v =>
    rw [e] at spec; obtain ⟨⟨i,positive⟩,ker,_⟩ := spec
    exact ⟨v,fun h => (ne_of_gt positive) (congrFun h i),ker⟩
end CubicRadicalHeight
