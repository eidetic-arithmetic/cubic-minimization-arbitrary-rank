import CubicPenaltyPencil
import CubicLocalBox

namespace CubicQuarticPenalty
open CubicDeformedBox CubicMomentRows CubicMomentPencil CubicPencilHeight CubicPenaltyLimit CubicLocalBox Matrix
open scoped BigOperators Topology Filter
variable {n : ℕ}

private theorem derivative_mass (p : Terms n) (i : Fin n) (h : ∀ s∈p,degree s.2≤4) :
    weight (derivativeTerms p i)≤4*weight p := by
  induction p with
  | nil => simp [CubicMomentRows.weight,derivativeTerms]
  | cons t p ih =>
    have tail := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have le : (t.2 i:ℤ)≤4 := by exact_mod_cast (deg_le t.2 i).trans (h t (by simp))
    by_cases z : t.2 i=0
    · simp only [derivativeTerms,List.flatMap_cons,z,if_true,List.nil_append] at *
      change _≤4*(|t.1|+weight p); linarith [abs_nonneg t.1]
    · have mul := mul_le_mul_of_nonneg_left le (abs_nonneg t.1)
      change CubicMomentRows.weight (_ ++ _)≤4*(|t.1|+weight p)
      simp only [z,if_false,List.singleton_append]
      change |t.1*(t.2 i:ℤ)|+weight (derivativeTerms p i)≤_
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]; linarith

private theorem slope (q : Terms n) (hq : ∀ s∈q,degree s.2≤4) (e j : Id n) :
    |pencil q 1 e j|≤8*weight q := by
  by_cases h : Standard e
  · simp [pencil,entries,h]; have := weight_nonneg q; omega
  · simp [pencil,entries,h]; apply (abs_sub ..).trans
    apply (add_le_add (coeff_abs _ _ _) (coeff_abs _ _ _)).trans
    have two (i : Fin n) : CubicMomentRows.weight (derivativeTerms q i)+CubicMomentRows.weight (derivativeTerms q i)≤8*CubicMomentRows.weight q := by linarith [derivative_mass q i hq]
    exact two _

private theorem affine (g q : Terms n) (k : ℤ) (c : Fin 3) (e j : Id n) :
    mixed g (perturbed g q k) c e j=pencil g c e j+(if c=1 then k*pencil q 1 e j else 0) := by
  by_cases h : Standard e <;> fin_cases c <;>
    simp [mixed,h,CubicPenaltyPencil.affine] <;> simp [pencil,entries,h,coeffRow,derivativeTerms]

abbrev I (n : ℕ) := Sum (Id n) (Id n)
noncomputable def matrix (g q : Terms n) : Pencil (I n) :=
  ![fromBlocks (pencil g 0) 0 0 1, fromBlocks (pencil g 1) (pencil q 1) (-1) 0, fromBlocks (pencil g 2) 0 0 0]

private theorem three {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Pencil ι) (u t : ℝ) (i j : ι) :
    matrixAt A u t i j=(A 0 i j:ℝ)+u*(A 1 i j:ℝ)+t*(A 2 i j:ℝ) := by
  simp [matrixAt,Fin.sum_univ_succ,factor,indicator]; ring
private theorem blocks (g q : Terms n) (u t : ℝ) :
    matrixAt (matrix g q) u t=fromBlocks (matrixAt (pencil g) u t) (u • (pencil q 1).map (Int.cast : ℤ → ℝ)) ((-u) • 1) 1 := by
  classical
  ext i j; rw [three]
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [matrix,three,Matrix.fromBlocks]
    | inr j => simp [matrix,Matrix.fromBlocks]
  | inr i =>
    cases j <;> rename_i j <;> by_cases h : i=j <;> simp [matrix,Matrix.fromBlocks,Matrix.one_apply,h]

theorem determinant_at (g q : Terms n) (k : ℤ) (t : ℝ) :
    (matrixAt (matrix g q) k t).det=(matrixAt (mixed g (perturbed g q k)) k t).det := by
  rw [blocks,det_fromBlocks_one₂₂,Matrix.mul_smul,Matrix.mul_one]
  congr 1; ext e j
  simp [Matrix.smul_apply,smul_eq_mul,three,affine]; ring

private theorem bounds (g q : Terms n) (hg : ∀ s∈g,degree s.2≤3) (hq : ∀ s∈q,degree s.2≤4)
    (c : Fin 3) (e j : I n) : |matrix g q c e j|≤2+6*weight g+8*weight q := by
  have G := entry_bound g hg
  have Q := slope q hq
  have gw := weight_nonneg g; have qw := weight_nonneg q
  have iz (i j : Id n) : |(1 : Matrix (Id n) (Id n) ℤ) i j|≤1 := by by_cases h : i=j <;> simp [Matrix.one_apply,h]
  cases e with
  | inl e =>
    cases j with
    | inl j => fin_cases c <;> simp [matrix] <;> linarith [G 0 e j,G 1 e j,G 2 e j]
    | inr j => fin_cases c <;> simp [matrix] <;> linarith [Q e j]
  | inr e => cases j <;> rename_i j <;> fin_cases c <;> simp [matrix] <;> linarith [iz e j]

def gapCap (g q : Terms n) := cap (I n) (2+6*weight g+8*weight q)
theorem component_root (g q : Terms n) (hg : ∀ s∈g,degree s.2≤3) (hq : ∀ s∈q,degree s.2≤4)
    (K : Set (V n)) (closed : IsClosed K) (a : V n) (ha : a∈box n ∩ K) (z : eval q a=0)
    (nn : ∀ x∈box n ∩ K,0≤eval q x) (away : ∀ x∈box n ∩ K,eval q x=0 → x∈interior K)
    (best : ∀ v∈box n ∩ K,eval q v=0 → eval g a≤eval g v) :
    ∃ F : Polynomial ℤ,F≠0 ∧ (∀ k,|F.coeff k|≤gapCap g q) ∧ (F.map (Int.castRingHom ℝ)).IsRoot (eval g a) := by
  classical
  obtain ⟨x,rel,lim,_⟩ := component_limits g q K closed a ha z nn away best
  let p := fun m : ℕ => perturbed g q ((m:ℤ)+1)
  have hp (m) : ∀ s∈p m,degree s.2≤4 := by
    intro s hs; rcases List.mem_append.mp hs with h|h
    · exact (hg s h).trans (by decide)
    · change s∈scale ((m:ℤ)+1) q at h; unfold scale at h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; exact hq v hv
  have all (m) := approximation (p m)
  choose v hv mv opts using all
  choose b hb rb lo hi using fun m : ℕ => opts m ((m:ℝ)+1) (by positivity)
  let eqns (m : ℕ) := ∀ i,(x m i)^5=(x m i)^4-((m:ℝ)+1)*(x m i*(x m i-1))*eval (derivativeTerms (p m) i) (x m)
  let y (m : ℕ) := if eqns m then x m else b m
  have ry (m i) : (y m i)^5=(y m i)^4-((m:ℝ)+1)*(y m i*(y m i-1))*eval (derivativeTerms (p m) i) (y m) := by
    by_cases h : eqns m
    · simpa [y,h] using h i
    · simpa [y,h] using rb m i
  have agree : (fun m => eval g (x m)) =ᶠ[Filter.atTop] (fun m => eval g (y m)) := by
    filter_upwards [rel] with m hm; simp [y,show eqns m from hm]
  have reg : ∃ u t : ℝ,(matrixAt (matrix g q) u t).det≠0 := by
    refine ⟨0,8*(weight g:ℝ)+1,?_⟩
    rw [blocks,zero_smul,neg_zero,zero_smul,det_fromBlocks_one₂₂,zero_mul,sub_zero]; exact regular g hg
  obtain ⟨i,ne,root⟩ := limit_root (matrix g q) reg _ _ (lim.congr' agree) (fun m => by
    have det := determinant_at g q ((m:ℤ)+1) (eval g (y m))
    push_cast at det; rw [det]; exact mixed_relations g (p m) hg (hp m) _ _ (ry m))
  exact ⟨row (matrix g q) i,ne,height _ _ (by have := weight_nonneg g; have := weight_nonneg q; omega) (bounds g q hg hq) i,root⟩

theorem component_gap (g q : Terms n) (hg : ∀ s∈g,degree s.2≤3) (hq : ∀ s∈q,degree s.2≤4)
    (K : Set (V n)) (closed : IsClosed K) (a : V n) (ha : a∈box n ∩ K) (z : eval q a=0)
    (nn : ∀ x∈box n ∩ K,0≤eval q x) (away : ∀ x∈box n ∩ K,eval q x=0 → x∈interior K)
    (best : ∀ v∈box n ∩ K,eval q v=0 → eval g a≤eval g v)
    (nz : eval g a≠0) : 1/((gapCap g q:ℝ)+1) < |eval g a| := by
  obtain ⟨F,ne,size,root⟩ := component_root g q hg hq K closed a ha z nn away best
  have g0 := weight_nonneg g; have q0 := weight_nonneg q
  exact CubicRootSeparation.small_root _ ne _ (by unfold gapCap cap; positivity) size _ nz root

theorem global_gap (g q : Terms n) (hg : ∀ s∈g,degree s.2≤3) (hq : ∀ s∈q,degree s.2≤4)
    (nn : ∀ x∈box n,0≤eval q x) (a : V n) (ha : a∈locus q) (best : IsMinOn (eval g) (locus q) a)
    (nz : eval g a≠0) : 1/((gapCap g q:ℝ)+1) < |eval g a| := by
  exact component_gap g q hg hq Set.univ isClosed_univ a ⟨ha.1,Set.mem_univ _⟩ ha.2
    (fun v hv => nn v hv.1) (by simp) (fun v hv z => best ⟨hv.1,z⟩) nz

end CubicQuarticPenalty
