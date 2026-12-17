import CubicPenaltyLimit
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace CubicPenaltyPencil
open CubicDeformedBox CubicMomentRows CubicPencilHeight CubicMomentPencil CubicPenaltyLimit Matrix
open scoped BigOperators Filter
variable {n : ℕ}

private theorem row_append (p q : Terms n) (idx : Exponent n → Id n) (j : Id n) :
    coeffRow (p++q) idx j=coeffRow p idx j+coeffRow q idx j := by simp [coeffRow]
private theorem row_scale (k : ℤ) (q : Terms n) (idx : Exponent n → Id n) (j : Id n) :
    coeffRow (scale k q) idx j=k*coeffRow q idx j := by
  induction q with
  | nil => simp [scale,coeffRow]
  | cons s q ih =>
    change k*s.1*unitRow (idx s.2) j+coeffRow (scale k q) idx j=k*(s.1*unitRow (idx s.2) j+coeffRow q idx j)
    rw [ih]; ring
private theorem derivative_append (g q : Terms n) (i : Fin n) :
    derivativeTerms (g++q) i=derivativeTerms g i++derivativeTerms q i := by simp [derivativeTerms]
private theorem derivative_scale (k : ℤ) (q : Terms n) (i : Fin n) :
    derivativeTerms (scale k q) i=scale k (derivativeTerms q i) := by
  induction q with
  | nil => rfl
  | cons s q ih =>
    by_cases z : s.2 i=0 <;> simp [derivativeTerms,scale,z,mul_assoc] at * <;> exact ih

theorem affine (g q : Terms n) (k : ℤ) (c : Fin 3) (e j : Id n) :
    pencil (perturbed g q k) c e j=pencil g c e j+k*(pencil q c e j-pencil [] c e j) := by
  by_cases h : Standard e <;> fin_cases c <;>
    simp [pencil,entries,h,perturbed,row_append,row_scale,derivative_append,derivative_scale,
      show ∀ idx : Exponent n → Id n,coeffRow [] idx j=0 by intro idx; rfl,
      show ∀ i : Fin n,derivativeTerms ([] : Terms n) i=[] by intro i; rfl] <;> ring

abbrev I (n : ℕ) := Sum (Id n) (Id n)
private noncomputable def topRight (q : Terms n) := pencil q 1-pencil ([] : Terms n) 1
private noncomputable def mat (g q : Terms n) : Pencil (I n) :=
  ![fromBlocks (pencil g 0) 0 0 1,
    fromBlocks (pencil g 1+(pencil q 0-pencil ([] : Terms n) 0)) (topRight q) (-1) 0,
    fromBlocks (pencil g 2) 0 0 0]

private theorem c2 (g q : Terms n) : pencil g 2=pencil q 2 := by
  ext e j; by_cases h : Standard e <;> simp [pencil,entries,h]

private noncomputable def reals {ι : Type*} (M : Matrix ι ι ℤ) : Matrix ι ι ℝ := M.map Int.cast
private theorem three {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Pencil ι) (u t : ℝ) (i j : ι) :
    matrixAt A u t i j=(A 0 i j:ℝ)+u*(A 1 i j:ℝ)+t*(A 2 i j:ℝ) := by
  simp [matrixAt,Fin.sum_univ_succ,factor,indicator]; ring
private noncomputable def top (g q : Terms n) (u t : ℝ) : Matrix (Id n) (Id n) ℝ :=
  matrixAt (pencil g) u t+u • (reals (pencil q 0)-reals (pencil ([] : Terms n) 0))

private theorem blocks (g q : Terms n) (u t : ℝ) :
    matrixAt (mat g q) u t=fromBlocks (top g q u t) (u • reals (topRight q)) ((-u) • 1) 1 := by
  classical
  ext i j
  rw [three]
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [mat,top,reals,three,Matrix.fromBlocks]; ring
    | inr j => simp [mat,reals,Matrix.fromBlocks]
  | inr i =>
    cases j with
    | inl j => by_cases e : i=j <;> simp [mat,Matrix.fromBlocks,Matrix.one_apply,e]
    | inr j => by_cases e : i=j <;> simp [mat,Matrix.fromBlocks,Matrix.one_apply,e]

theorem determinant_at (g q : Terms n) (k : ℤ) (t : ℝ) :
    (matrixAt (mat g q) k t).det=(matrixAt (pencil (perturbed g q k)) k t).det := by
  rw [blocks,det_fromBlocks_one₂₂,Matrix.mul_smul,Matrix.mul_one]
  congr 1; ext e j
  simp only [top,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    three,reals,Matrix.map_apply,topRight,affine,Int.cast_add,Int.cast_sub,Int.cast_mul,c2 q ([] : Terms n)]
  ring

private theorem bound (g q : Terms n) (hg : ∀ s∈g,degree s.2≤3) (hq : ∀ s∈q,degree s.2≤3)
    (c : Fin 3) (e j : I n) :
    |mat g q c e j|≤7+6*weight g+6*weight q := by
  have G := entry_bound g hg
  have Q := entry_bound q hq
  have Z := entry_bound ([] : Terms n) (by simp)
  have gw := weight_nonneg g
  have qw := weight_nonneg q
  have iz (i j : Id n) : |(1 : Matrix (Id n) (Id n) ℤ) i j|≤1 := by by_cases h : i=j <;> simp [Matrix.one_apply,h]
  cases e with
  | inl e =>
    cases j with
    | inl j =>
      fin_cases c <;> simp [mat]
      · linarith [G 0 e j]
      · apply (abs_add_le ..).trans
        have h := abs_sub (pencil q 0 e j) (pencil ([] : Terms n) 0 e j)
        have z := Z 0 e j; change _ ≤ 2+6*0 at z
        linarith [G 1 e j,Q 0 e j]
      · linarith [G 2 e j]
    | inr j =>
      fin_cases c <;> simp [mat,topRight]
      · linarith
      · apply (abs_sub ..).trans
        have z := Z 1 e j; change _ ≤ 2+6*0 at z; linarith [Q 1 e j]
      · linarith
  | inr e =>
    cases j with
    | inl j => fin_cases c <;> simp [mat] <;> linarith [iz e j]
    | inr j => fin_cases c <;> simp [mat] <;> linarith [iz e j]

def gapCap (g q : Terms n) := cap (I n) (7+6*weight g+6*weight q)

/-- Effective separation of all nonzero constrained minima, even when
the zero set has several components or positive dimension. -/
theorem minimum_gap (g q : Terms n) (hg : ∀ s∈g,degree s.2≤3) (hq : ∀ s∈q,degree s.2≤3)
    (nn : ∀ x∈box n,0≤eval q x) (a : V n) (ha : a∈locus q)
    (best : IsMinOn (eval g) (locus q) a) (nz : eval g a≠0) :
    1/((gapCap g q:ℝ)+1) < |eval g a| := by
  obtain ⟨x,_,rel,lim⟩ := limiting_values g q nn a ha best
  have reg : ∃ u t : ℝ,(matrixAt (mat g q) u t).det≠0 := by
    refine ⟨0,8*(weight g:ℝ)+1,?_⟩
    rw [blocks,zero_smul,neg_zero,zero_smul,det_fromBlocks_one₂₂,zero_mul,sub_zero,top,zero_smul,add_zero]
    exact regular g hg
  apply limiting_gap (mat g q) _ (by have := weight_nonneg g; have := weight_nonneg q; omega) (bound g q hg hq) reg _ _ nz lim
  intro m
  have det := determinant_at g q ((m:ℤ)+1) (eval (perturbed g q ((m:ℤ)+1)) (x m))
  push_cast at det
  rw [det]; exact on_relations _ (perturbed_degree g q _ hg hq) _ _ (rel m)

/-- The same bounded equation applies to any limit of local critical
values satisfying the perturbation relations eventually. Finite missing
indices are filled by ordinary unconstrained box minimizers. -/
theorem critical_root (g q : Terms n) (hg : ∀ s∈g,degree s.2≤3) (hq : ∀ s∈q,degree s.2≤3)
    (x : ℕ → V n) (a : ℝ)
    (rel : ∀ᶠ (m : ℕ) in Filter.atTop,∀ i,
      (x m i)^5=(x m i)^4-((m:ℝ)+1)*(x m i*(x m i-1))*eval (derivativeTerms (perturbed g q ((m:ℤ)+1)) i) (x m))
    (lim : Filter.Tendsto (fun m : ℕ => eval (perturbed g q ((m:ℤ)+1)) (x m)) Filter.atTop (nhds a)) :
    ∃ F : Polynomial ℤ,F≠0 ∧ F.natDegree≤Fintype.card (I n) ∧
      (∀ k,|F.coeff k|≤gapCap g q) ∧ (F.map (Int.castRingHom ℝ)).IsRoot a := by
  classical
  let P := fun m : ℕ => perturbed g q ((m:ℤ)+1)
  have all (m) := approximation (P m)
  choose v hv mv opts using all
  choose b hb rb lo hi using fun m : ℕ => opts m ((m:ℝ)+1) (by positivity)
  let eqns (m : ℕ) := ∀ i,(x m i)^5=(x m i)^4-((m:ℝ)+1)*(x m i*(x m i-1))*eval (derivativeTerms (P m) i) (x m)
  let z (m : ℕ) := if eqns m then x m else b m
  have rz (m i) : (z m i)^5=(z m i)^4-((m:ℝ)+1)*(z m i*(z m i-1))*eval (derivativeTerms (P m) i) (z m) := by
    by_cases h : eqns m
    · simpa [z,h] using h i
    · simpa [z,h] using rb m i
  have agree : (fun m => eval (P m) (x m)) =ᶠ[Filter.atTop] (fun m => eval (P m) (z m)) := by
    filter_upwards [rel] with m hm
    simp [z,show eqns m from hm]
  have reg : ∃ u t : ℝ,(matrixAt (mat g q) u t).det≠0 := by
    refine ⟨0,8*(weight g:ℝ)+1,?_⟩
    rw [blocks,zero_smul,neg_zero,zero_smul,det_fromBlocks_one₂₂,zero_mul,sub_zero,top,zero_smul,add_zero]
    exact regular g hg
  obtain ⟨i,nonzero,root⟩ := limit_root (mat g q) reg (fun m => eval (P m) (z m)) a (lim.congr' agree) (fun m => by
    have det := determinant_at g q ((m:ℤ)+1) (eval (P m) (z m))
    push_cast at det
    rw [det]; exact on_relations _ (perturbed_degree g q _ hg hq) _ _ (rz m))
  refine ⟨row (mat g q) i,nonzero,?_,height _ _ (by have := weight_nonneg g; have := weight_nonneg q; omega) (bound g q hg hq) i,root⟩
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)

end CubicPenaltyPencil
