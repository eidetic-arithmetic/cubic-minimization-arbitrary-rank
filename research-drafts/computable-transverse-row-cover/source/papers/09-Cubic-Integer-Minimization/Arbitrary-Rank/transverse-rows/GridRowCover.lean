import GridRowFormHeight
import GridTube

/-! The bounded integer family has the interface required by `GridTube`.
For the affine application the independent coordinates have already been projected. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

namespace GridRow

open NumberField Module
open EffectiveSubspace.Arithmetic.Roth.Subspace
open AffineRays.SubspaceTubes
open scoped Classical

private def lift {n : ℕ} (z : Fin (n + 1) → ℤ) (h : ℕ) : Fin (n + 2) → ℤ :=
  Fin.lastCases (h : ℤ) z

private def coefficientBox (cap : ℕ) : Finset ℤ := Finset.Icc (-(cap : ℤ)) cap

/-- All coefficient-bounded affine rows with a nonzero direction block. -/
def rows (n cap : ℕ) : Finset ((Fin (n+1) → ℤ) × ℤ) :=
  let box := coefficientBox cap
  ((Finset.univ : Finset ((Fin (n+1) → ↥box) × ↥box)).image
    fun r => (fun j => (r.1 j : ℤ), (r.2 : ℤ))).filter fun r => r.1 ≠ 0

private theorem row_mem {n cap : ℕ} {v : Fin (n + 1) → ℤ} {b : ℤ} :
    (v, b) ∈ rows n cap ↔ v ≠ 0 ∧ (∀ i, |v i| ≤ (cap : ℤ)) ∧ |b| ≤ (cap : ℤ) := by
  unfold rows
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r, hr, hbr⟩, hv⟩
    subst v b
    exact ⟨hv, fun i => abs_le.mpr (Finset.mem_Icc.mp (r.1 i).property),
      abs_le.mpr (Finset.mem_Icc.mp r.2.property)⟩
  · rintro ⟨hv, h, hb⟩
    exact ⟨⟨(fun i => ⟨v i, Finset.mem_Icc.mpr (abs_le.mp (h i))⟩,
      ⟨b, Finset.mem_Icc.mpr (abs_le.mp hb)⟩), rfl, rfl⟩, hv⟩

theorem rows_transverse {n cap : ℕ} {d : Fin (n+1) → ℝ}
    (hd : LinearIndependent ℚ d) :
    ∀ r ∈ rows n cap, (∑ i, (r.1 i : ℝ) * d i) ≠ 0 := by
  rintro ⟨v, b⟩ hrow he
  apply (row_mem.mp hrow).1
  have he' : ∑ i, (v i : ℚ) • d i = 0 := by
    change (∑ i, ((v i : ℚ) : ℝ) * d i) = 0
    simpa only [Rat.cast_intCast] using he
  funext i
  exact_mod_cast (Fintype.linearIndependent_iff.mp hd) (fun i => (v i : ℚ)) he' i

private theorem in_rows_of_short {n cap : ℕ} {h : ℕ} {z : Fin (n+1) → ℤ} (hh : 1 ≤ h)
    (hr : Short (lift z h) cap) :
    ∃ r ∈ rows n cap, (∑ i, r.1 i * z i) = r.2 * h := by
  obtain ⟨a, ha, hac, he⟩ := hr
  let v : Fin (n+1) → ℤ := fun i => a i.castSucc
  let b : ℤ := -a (Fin.last (n+1))
  have he' : (∑ i, v i * z i) = b * h := by
    rw [dotProduct, Fin.sum_univ_castSucc] at he
    simp only [lift, Fin.lastCases_castSucc, Fin.lastCases_last] at he
    dsimp [v, b]
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left he
  refine ⟨(v, b), row_mem.mpr ⟨?_, fun i => hac _, by simpa [b] using hac (Fin.last (n+1))⟩, he'⟩
  intro hn
  have hzero : b * (h : ℤ) = 0 := by simpa [hn] using he'.symm
  have hb : b = 0 := (mul_eq_zero.mp hzero).resolve_right (by exact_mod_cast (by omega : h ≠ 0))
  apply ha
  funext i
  induction i using Fin.lastCases with
  | last => simpa [b] using hb
  | cast i => exact congrFun hn i

variable {K : Type} [Field K] [NumberField K] [Normal ℚ K]

def frame {n : ℕ} (u w : Fin n → K) : Fin (n+2) → Fin (n+2) → K :=
  tubeForm (Fin.cons 0 u) (Fin.cons 0 w)


omit [NumberField K] [Normal ℚ K] in
private theorem frame_entry {n : ℕ} (u w : Fin n → K) (i j : Fin (n+2)) :
    frame u w i j = 0 ∨ frame u w i j = 1 ∨
      (∃ k, frame u w i j = -u k) ∨ ∃ k, frame u w i j = -w k := by
  unfold frame tubeForm
  by_cases hz : i.val = 0
  · by_cases h : j.val = 0 <;> simp [hz, h]
  by_cases hl : i.val = n+1
  · by_cases h : j.val = n+1 <;> simp [hl, h]
  by_cases he : j = i
  · subst j
    simp [hz, hl]
  let k : Fin n := ⟨i.val-1, by omega⟩
  have hindex (h : i.val < n+1) : (⟨i.val, h⟩ : Fin (n+1)) = k.succ := by
    apply Fin.ext
    simp [k]
    omega
  by_cases hj : j.val = 0
  · refine Or.inr (Or.inr (Or.inl ⟨k, ?_⟩))
    simp [hz, hl, he, hj, hindex]
  by_cases hjl : j.val = n+1
  · refine Or.inr (Or.inr (Or.inr ⟨k, ?_⟩))
    simp [hz, hl, he, hjl, hindex]
  · simp [hz, hl, he, hj, hjl]

omit [Normal ℚ K] in
/-- A single common denominator and one bound under every embedding suffice
for the affine heights of all conjugated shifted-tube frames. -/
theorem frameHeight_of_house {n C B : ℕ} (u w : Fin n → K) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (integral_u : ∀ i, IsIntegral ℤ ((C : K) * u i))
    (integral_w : ∀ i, IsIntegral ℤ ((C : K) * w i))
    (house_u : ∀ (e : K →+* ℂ) i, ‖e (u i)‖ ≤ (B : ℝ))
    (house_w : ∀ (e : K →+* ℂ) i, ‖e (w i)‖ ≤ (B : ℝ))
    (σ : K ≃ₐ[ℚ] K) (i : Fin (n+2)) :
    formHeight (σ ∘ frame u w i) ≤ (Nat.clog 2 (C * B) : ℝ) := by
  let τ : K →ₐ[ℤ] K := { σ.toRingHom with commutes' := fun z => map_intCast σ z }
  apply formHeight_le_clog hC hB
  · intro j
    rcases frame_entry u w i j with he | he | ⟨k, he⟩ | ⟨k, he⟩
    · simpa [he] using (isIntegral_zero : IsIntegral ℤ (0 : K))
    · simpa [he] using isIntegral_natCast (R := ℤ) (B := K) C
    · simpa [he, τ, mul_neg] using ((integral_u k).map τ).neg
    · simpa [he, τ, mul_neg] using ((integral_w k).map τ).neg
  · intro v j
    rw [← v.norm_embedding_eq]
    let e : K →+* ℂ := v.embedding.comp σ.toRingHom
    change ‖e (frame u w i j)‖ ≤ (B : ℝ)
    rcases frame_entry u w i j with he | he | ⟨k, he⟩ | ⟨k, he⟩
    · simp [he]
    · simpa [he] using (Nat.one_le_cast.mpr hB : (1 : ℝ) ≤ B)
    · simpa [he] using house_u e k
    · simpa [he] using house_w e k

omit [NumberField K] [Normal ℚ K] in
private theorem frame_first {n : ℕ} (u w : Fin n → K) (x : Fin (n+2) → K) :
    frame u w 0 ⬝ᵥ x = x 0 := by
  have he : frame u w 0 = Pi.single 0 1 := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp [frame, tubeForm]
    · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [frame, tubeForm, hj, hv]
  rw [he, single_dotProduct, one_mul]

omit [NumberField K] [Normal ℚ K] in
private theorem frame_last {n : ℕ} (u w : Fin n → K) (x : Fin (n+2) → K) :
    frame u w (Fin.last (n+1)) ⬝ᵥ x = x (Fin.last (n+1)) := by
  have he : frame u w (Fin.last (n+1)) = Pi.single (Fin.last (n+1)) 1 := by
    funext j
    by_cases hj : j = Fin.last (n+1)
    · subst j
      simp [frame, tubeForm]
    · have hv : j.val ≠ n + 1 := fun h => hj (Fin.ext h)
      simp [frame, tubeForm, hj, hv]
  rw [he, single_dotProduct, one_mul]

omit [NumberField K] [Normal ℚ K] in
private theorem frame_middle {n : ℕ} (u w : Fin n → K) (x : Fin (n+2) → K) (i : Fin n) :
    frame u w i.succ.castSucc ⬝ᵥ x =
      x i.succ.castSucc - u i * x 0 - w i * x (Fin.last (n+1)) := by
  have hn : n ≠ i.val := by omega
  have hu (hi : i.val+1 < n+1) : (Fin.cons 0 u : Fin (n+1) → K) ⟨i.val+1, hi⟩ = u i := rfl
  have hw (hi : i.val+1 < n+1) : (Fin.cons 0 w : Fin (n+1) → K) ⟨i.val+1, hi⟩ = w i := rfl
  have he : frame u w i.succ.castSucc =
      Pi.single i.succ.castSucc 1 - Pi.single 0 (u i) - Pi.single (Fin.last (n+1)) (w i) := by
    funext j
    have hz : j.val = 0 ↔ j = 0 := ⟨fun h => Fin.ext h, by rintro rfl; rfl⟩
    have hh : j.val = n + 1 ↔ j = Fin.last (n+1) := ⟨fun h => Fin.ext h, by rintro rfl; rfl⟩
    simp [frame, tubeForm, hn, hz, hh, hu, hw, Pi.single_apply, eq_comm]
  rw [he, sub_dotProduct, sub_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct, one_mul]

omit [NumberField K] [Normal ℚ K] in
private theorem raw_eq_grid_product {n : ℕ} (embedding : K →+* ℂ) (u₀ w₀ : Fin n → K)
    (a : Fin (n+1) → ℝ) (u : Fin n → ℝ)
    (hu : ∀ i, embedding (u₀ i) = (u i : ℂ))
    (hw : ∀ i, embedding (w₀ i) = ((a i.succ - u i * a 0 : ℝ) : ℂ))
    (z : Fin (n+1) → ℤ) (h : ℕ) :
    raw embedding (frame u₀ w₀) (lift z h) =
      |(z 0 : ℝ)| * (∏ i, |GridTube.form a u z h i|) * h := by
  rw [raw, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have hfirst : (0 : Fin (n+1)).castSucc = 0 := rfl
  rw [hfirst, frame_first]
  have hz0 : Fin.lastCases (h : ℤ) z (0 : Fin (n+2)) = z 0 := by
    rw [← hfirst, Fin.lastCases_castSucc]
  simp only [frame_last, frame_middle, intVec, lift,
    Fin.lastCases_castSucc, Fin.lastCases_last, hz0]
  simp only [map_sub, map_mul, map_intCast, hu, hw, Complex.norm_intCast]
  simp only [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, GridTube.form, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]


/-- The arithmetic theorem supplies the actual fixed row family used by the grid bound. -/
theorem rows_of_subspace {n parameter degree formHeightCap discrCap cap : ℕ}
    (subspace : EffectiveSubspace.Statement)
    (embedding : K →+* ℂ) (u₀ w₀ : Fin n → K)
    (a : Fin (n+1) → ℝ) (u : Fin n → ℝ)
    (hu : ∀ i, embedding (u₀ i) = (u i : ℂ))
    (hw : ∀ i, embedding (w₀ i) = ((a i.succ - u i * a 0 : ℝ) : ℂ))
    (degree_le : finrank ℚ K ≤ degree)
    (form_bound : ∀ (σ : K ≃ₐ[ℚ] K) i, formHeight (σ ∘ frame u₀ w₀ i) ≤ (formHeightCap : ℝ))
    (disc_bound : Real.log |(discr K : ℝ)| ≤ (discrCap : ℝ))
    (small_cap : Real.exp (singleBound (n+2) ((n+2) * degree) degree parameter *
      (1 + (formHeightCap : ℝ) + discrCap)) ≤ (cap : ℝ))
    (large_cap : traceLimit degree (n+2) (degree * (4 ^ (n+2) * (n+3) ^ 2 * (1 + formHeightCap))) ≤ cap)
    {δ : ℝ} (saving_le : 1 / ((parameter : ℝ) + 1) ≤ δ) :
    ∀ (h : ℕ) (z : Fin (n+1) → ℤ) (M : ℝ),
      1 ≤ h → (h : ℝ) ≤ M → (∀ i, |(z i : ℝ)| ≤ M) →
      |(z 0 : ℝ)| * (∏ i, |GridTube.form a u z h i|) * h * M ^ δ ≤ 1 →
      ∃ r ∈ rows n cap, (∑ i, r.1 i * z i) = r.2 * h := by
  intro h z M hh hM hz test
  have hF : LinearIndependent K (frame u₀ w₀) := tubeFrame_linearIndependent (by omega) _ _
  have hLift : lift z h ≠ 0 := by
    intro he
    have hc := congrFun he (Fin.last (n+1))
    simp [lift] at hc
    omega
  have hSize (i : Fin (n+2)) : |(lift z h i : ℝ)| ≤ M := by
    induction i using Fin.lastCases with
    | last => simpa [lift, abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h)] using hM
    | cast i => simpa [lift] using hz i
  have ht : raw embedding (frame u₀ w₀) (lift z h) * M ^ δ ≤ 1 := by
    rw [raw_eq_grid_product embedding u₀ w₀ a u hu hw]
    exact test
  apply in_rows_of_short hh
  exact short_of_normal_subspace subspace (by omega) embedding _ hF degree_le form_bound disc_bound
    small_cap large_cap saving_le hLift hSize ht

end GridRow
