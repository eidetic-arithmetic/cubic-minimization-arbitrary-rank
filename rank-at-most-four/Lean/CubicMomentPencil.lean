import CubicMomentRows
import CubicPencilHeight
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace CubicMomentPencil
open CubicDeformedBox CubicMomentRows CubicPencilHeight Matrix
open scoped BigOperators
variable {n : ℕ}
abbrev R (n : ℕ) := Id n → ℤ

private noncomputable def badAxis (e : Id n) (h : ¬ Standard e) : Fin n :=
  Classical.choose (show ∃ i,5 ≤ exp e i by simpa [Standard] using h)
private theorem bad_ge (e : Id n) (h : ¬ Standard e) : 5 ≤ exp e (badAxis e h) :=
  Classical.choose_spec (show ∃ i,5 ≤ exp e i by simpa [Standard] using h)
def atShift (e : Exponent n) (q : Exponent n) := encode (e+q)

noncomputable def entries (p : Terms n) (e : Id n) : Fin 3 → R n :=
  if h : Standard e then
    ![-coeffRow p (atShift (exp e)),0,unitRow e]
  else
    let i := badAxis e h
    let b := padding e i
    ![unitRow e-unitRow (encode (b+axis i 4)),
      coeffRow (derivativeTerms p i) (atShift (b+axis i 2))-
        coeffRow (derivativeTerms p i) (atShift (b+axis i 1)),0]

noncomputable def pencil (p : Terms n) : Pencil (Id n) := fun c e j => entries p e c j

private theorem dot_zero (v : Id n → ℝ) : dot 0 v=0 := by simp [dot]
private theorem dot_neg (r : R n) (v : Id n → ℝ) : dot (-r) v= -dot r v := by simp [dot,←Finset.sum_neg_distrib]
theorem action (p : Terms n) (N t : ℝ) (v : Id n → ℝ) (e : Id n) :
    (matrixAt (pencil p) N t *ᵥ v) e =
      dot (entries p e 0) v+N*dot (entries p e 1) v+t*dot (entries p e 2) v := by
  simp only [mulVec,dotProduct,matrixAt,pencil,Fin.sum_univ_succ,Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp [factor,indicator,dot,add_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm,add_assoc]

theorem standard_action (p : Terms n) (N t : ℝ) (v : Id n → ℝ) (e : Id n) (h : Standard e) :
    (matrixAt (pencil p) N t *ᵥ v) e =
      -score p (fun q => v (atShift (exp e) q))+t*v e := by
  rw [action]; simp [entries,h,dot_zero,dot_neg,dot_coeff,dot_unit]

theorem other_action (p : Terms n) (N t : ℝ) (v : Id n → ℝ) (e : Id n) (h : ¬Standard e) :
    let i := badAxis e h
    let b := padding e i
    (matrixAt (pencil p) N t *ᵥ v) e =
      v e-v (encode (b+axis i 4))+N*(score (derivativeTerms p i) (fun q => v (atShift (b+axis i 2) q))-
        score (derivativeTerms p i) (fun q => v (atShift (b+axis i 1) q))) := by
  rw [action]; simp [entries,h,dot_zero,dot_sub,dot_coeff,dot_unit]

theorem shifted_score (p : Terms n) (x : V n) (b : Exponent n)
    (h : ∀ s∈p, degree (b+s.2) ≤ bound n) :
    score p (fun q => power (exp (atShift b q)) x)=power b x*eval p x := by
  induction p with
  | nil => simp [score,eval]
  | cons s p ih =>
    change (s.1:ℝ)*power (exp (atShift b s.2)) x+score p (fun q => power (exp (atShift b q)) x)=power b x*((s.1:ℝ)*power s.2 x+eval p x)
    rw [ih (fun t ht => h t (List.mem_cons_of_mem _ ht)),atShift,encode_exp _ (h s (by simp)),power_add]; ring

/-- The evaluation row may observe a cubic while the derivative rows
come from a quartic. A quartic derivative has degree at most three, so
its two-coordinate shift still fits the same finite row index. -/
noncomputable def mixed (g p : Terms n) : Pencil (Id n) := fun c e j =>
  if Standard e then pencil g c e j else pencil p c e j

theorem mixed_action (g p : Terms n) (N t : ℝ) (v : Id n → ℝ) (e : Id n) :
    (matrixAt (mixed g p) N t *ᵥ v) e =
      if Standard e then (matrixAt (pencil g) N t *ᵥ v) e else (matrixAt (pencil p) N t *ᵥ v) e := by
  by_cases h : Standard e <;> simp [matrixAt,mixed,mulVec,dotProduct,h]

theorem partial_four (p : Terms n) (i : Fin n) (h : ∀ t∈p,degree t.2≤4) :
    ∀ s∈derivativeTerms p i,degree s.2≤3 := by
  intro s hs; obtain ⟨t,ht,op⟩ := List.mem_flatMap.mp hs
  split at op
  · contradiction
  · obtain rfl := List.mem_singleton.mp op
    have e := degree_lower t.2 i ‹_›; have := h t ht; dsimp only; omega

theorem mixed_relations (g p : Terms n) (hg : ∀ s∈g,degree s.2≤3) (hp : ∀ s∈p,degree s.2≤4)
    (x : V n) (N : ℝ) (rel : ∀ i,(x i)^5=(x i)^4-N*(x i*(x i-1))*eval (derivativeTerms p i) x) :
    (matrixAt (mixed g p) N (eval g x)).det=0 := by
  let v := fun e : Id n => power (exp e) x
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨v,?_,?_⟩
  · intro z
    have at0 := congrFun z (origin n)
    simp [v,exp,origin,power] at at0
  · funext e
    by_cases h : Standard e
    · rw [mixed_action,if_pos h,standard_action g _ _ _ _ h]
      have hb (s : ℤ × Exponent n) (hs : s∈g) : degree (exp e+s.2)≤bound n := by
        rw [degree_add]; exact Nat.add_le_add (standard_bound _ h) (hg _ hs)
      change -score g (fun q => power (exp (atShift (exp e) q)) x)+_=0
      rw [shifted_score g x _ hb]; dsimp [v]; ring
    · rw [mixed_action,if_neg h,other_action p _ _ _ _ h]
      let i := badAxis e h
      let b := padding e i
      have rebuild : b+axis i 5=exp e := reconstruct e i (bad_ge _ _)
      have deg : degree b+5=degree (exp e) := by rw [←degree_axis i 5,←degree_add,rebuild]
      have bd := degree_exp e
      have hb (k : ℕ) (hk : k≤2) (s : ℤ × Exponent n) (hs : s∈derivativeTerms p i) :
          degree (b+axis i k+s.2)≤bound n := by
        rw [degree_add,degree_add,degree_axis]; have := partial_four p i hp s hs; omega
      have hd : degree (b+axis i 4)≤bound n := by rw [degree_add,degree_axis]; omega
      change power (exp e) x-power (exp (encode (b+axis i 4))) x+
        N*(score (derivativeTerms p i) _-score (derivativeTerms p i) _)=0
      rw [shifted_score _ x _ (hb 2 (by decide)),shifted_score _ x _ (hb 1 (by decide)),
        encode_exp _ hd,←rebuild]
      simp only [power_add,power_axis,pow_one]
      linear_combination power b x*(rel i)

theorem on_relations (p : Terms n) (hc : ∀ s∈p,degree s.2≤3) (x : V n) (N : ℝ)
    (rel : ∀ i,(x i)^5=(x i)^4-N*(x i*(x i-1))*eval (derivativeTerms p i) x) :
    (matrixAt (pencil p) N (eval p x)).det=0 := by
  have eq : mixed p p=pencil p := by funext c e j; simp [mixed]
  rw [←eq]; exact mixed_relations p p hc (fun s hs => (hc s hs).trans (by decide)) x N rel

/-- A weighted maximum argument proves regularity of the very same pencil
that governs every boundary face, including the zero polynomial. -/
theorem regular (p : Terms n) (hc : ∀ s∈p,degree s.2≤3) :
    (matrixAt (pencil p) 0 (8*(weight p:ℝ)+1)).det ≠ 0 := by
  classical
  intro z
  obtain ⟨v,nz,ker⟩ := exists_mulVec_eq_zero_iff.mpr z
  let scale := fun e : Id n => (2:ℝ)^degree (exp e)
  have sp (e : Id n) : 0 < scale e := by dsimp [scale]; positivity
  let ratio := fun e : Id n => |v e| / scale e
  obtain ⟨e,_,best⟩ := Finset.exists_max_image Finset.univ ratio ⟨origin n,Finset.mem_univ _⟩
  have boundv (j : Id n) : |v j| ≤ ratio e*scale j :=
    (div_le_iff₀ (sp j)).mp (best j (Finset.mem_univ _))
  have exactv : ratio e*scale e=|v e| := div_mul_cancel₀ _ (sp e).ne'
  have pos : 0 < ratio e := by
    by_contra! hn
    apply nz; funext j
    exact abs_nonpos_iff.mp ((boundv j).trans (mul_nonpos_of_nonpos_of_nonneg hn (sp j).le))
  have k := congrFun ker e
  change (matrixAt (pencil p) 0 (8*(weight p:ℝ)+1) *ᵥ v) e=0 at k
  by_cases h : Standard e
  · rw [standard_action _ _ _ _ _ h] at k
    have bs (s : ℤ × Exponent n) (hs : s∈p) :
        |v (atShift (exp e) s.2)| ≤ ratio e*(scale e*8) := by
      apply (boundv _).trans (mul_le_mul_of_nonneg_left _ pos.le)
      have dd := hc s hs
      have dh : degree (exp e+s.2) ≤ bound n := by rw [degree_add]; exact Nat.add_le_add (standard_bound _ h) dd
      simp only [scale,atShift,encode_exp _ dh,degree_add,pow_add]
      apply mul_le_mul_of_nonneg_left _ (sp e).le
      exact (show (2:ℝ)^degree s.2 ≤ 2^3 from pow_le_pow_right₀ (by norm_num) dd).trans_eq (by norm_num)
    have B := score_bound p (fun q => v (atShift (exp e) q)) _ bs
    have H : (8*(weight p:ℝ)+1)*v e=score p (fun q => v (atShift (exp e) q)) := by linarith
    have hp : (0:ℝ) ≤ weight p := by exact_mod_cast weight_nonneg p
    have ht : 0 ≤ 8*(weight p:ℝ)+1 := by linarith
    rw [←H,abs_mul,abs_of_nonneg ht,←exactv] at B
    nlinarith [mul_pos pos (sp e)]
  · rw [other_action _ _ _ _ _ h] at k
    let i := badAxis e h
    let b := padding e i
    have eq : v e=v (encode (b+axis i 4)) := by simpa [i,b] using sub_eq_zero.mp (by simpa using k)
    have d5 : degree b+5=degree (exp e) := by rw [←degree_axis i 5,←degree_add,reconstruct _ _ (bad_ge e h)]
    have d4 : degree (b+axis i 4)≤bound n := by rw [degree_add,degree_axis]; have := degree_exp e; omega
    have strict : scale (encode (b+axis i 4)) < scale e := by
      simp only [scale,encode_exp _ d4,degree_add,degree_axis]; apply pow_lt_pow_right₀ (by norm_num); omega
    have comp := (boundv (encode (b+axis i 4))).trans_lt (mul_lt_mul_of_pos_left strict pos)
    rw [←eq,exactv] at comp
    exact lt_irrefl _ comp

theorem entry_bound (p : Terms n) (hc : ∀ s∈p,degree s.2≤3) (c : Fin 3) (e j : Id n) :
    |pencil p c e j| ≤ 2+6*weight p := by
  have w := weight_nonneg p
  have u (a : Id n) : |unitRow a j| ≤ 1 := by simp only [unitRow]; split <;> decide
  by_cases h : Standard e
  · fin_cases c <;> simp [pencil,entries,h]
    all_goals first | linarith [coeff_abs p (atShift (exp e)) j] | linarith [u e]
  · let i := badAxis e h
    let b := padding e i
    have dw := derivative_weight p i hc
    simp only [pencil,entries,dif_neg h]
    fin_cases c
    · change |unitRow e j-unitRow (encode (b+axis i 4)) j| ≤ _
      linarith [abs_sub (unitRow e j) (unitRow (encode (b+axis i 4)) j),u e,u (encode (b+axis i 4))]
    · change |coeffRow (derivativeTerms p i) (atShift (b+axis i 2)) j-coeffRow (derivativeTerms p i) (atShift (b+axis i 1)) j| ≤ _
      apply (abs_sub _ _).trans
      linarith [coeff_abs (derivativeTerms p i) (atShift (b+axis i 2)) j,coeff_abs (derivativeTerms p i) (atShift (b+axis i 1)) j]
    · change |(0:ℤ)| ≤ _; rw [abs_zero]; linarith

end CubicMomentPencil
