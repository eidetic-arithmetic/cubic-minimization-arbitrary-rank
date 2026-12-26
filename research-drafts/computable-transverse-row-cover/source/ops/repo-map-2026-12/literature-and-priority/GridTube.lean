import CubicArithmeticBeyondMinimization.Part3_SubspaceTubes

/- An independent check for PUB10D, release cda0a8d7766c30b9bdc519d9a7c1cbc942ee80d9.
   The assumption concerns a product of linear forms on the integer lattice.
   Supplying it by the numerical Subspace Theorem is a separate arithmetic step.
   The number of independent coordinates is n+1. -/
namespace GridTube

variable {n : ℕ}

/-- The n middle coordinates of the frame, with u i = d (i+1) / d 0. -/
def form (a : Fin (n+1) → ℝ) (u : Fin n → ℝ) (z : Fin (n+1) → ℤ) (h : ℕ) (i : Fin n) : ℝ :=
  z i.succ - u i * z 0 - (a i.succ - u i * a 0) * h

/-- The hyperplane data after rescaling a short row to have unit pairing with d.
The hypothesis is independent of q, B, the exponent β and the tube. -/
def RowInput (d a : Fin (n+1) → ℝ) (u : Fin n → ℝ) (δ A : ℝ) : Prop :=
  ∀ (h : ℕ) (z : Fin (n+1) → ℤ) (M : ℝ),
    1 ≤ h → (h : ℝ) ≤ M → (∀ i, |(z i : ℝ)| ≤ M) →
    |(z 0 : ℝ)| * (∏ i, |form a u z h i|) * h * M ^ δ ≤ 1 →
    ∃ (l : Fin (n+1) → ℝ) (c : ℝ),
      (∑ i, l i * z i) = c * h ∧
      1 ≤ |∑ i, l i * d i| ∧ (∑ i, |l i|) ≤ A ∧ |(∑ i, l i * a i) - c| ≤ A

private theorem residual
    {d a X : Fin (n+1) → ℝ} {u : Fin n → ℝ}
    {z : Fin (n+1) → ℤ} {h : ℕ} {q D R : ℝ}
    (hu : ∀ i : Fin n, d i.succ = u i * d 0)
    (hD : ∀ i, |u i| ≤ D)
    (hX : ∀ i, (z i : ℝ) = h * X i)
    (ht : ∀ i, |X i - (q * d i + a i)| ≤ R) (i : Fin n) :
    |form a u z h i| ≤ (h : ℝ) * ((1 + D) * R) := by
  let e := fun j => X j - (q * d j + a j)
  have he : form a u z h i = h * (e i.succ - u i * e 0) := by
    unfold form e
    rw [hX, hX, hu i]
    ring
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg h)
  calc
    _ ≤ |e i.succ| + |u i * e 0| := abs_sub _ _
    _ ≤ R + D * R := by
      rw [abs_mul]
      exact add_le_add (ht _) (mul_le_mul (hD _) (ht _) (abs_nonneg _) ((abs_nonneg _).trans (hD i)))
    _ = _ := by ring

private theorem coordinates
    {d a X : Fin (n+1) → ℝ} {z : Fin (n+1) → ℤ} {h : ℕ} {q D R : ℝ}
    (hd : ∀ i, |d i| ≤ D) (ha : ∀ i, |a i| ≤ D) (hD : 1 ≤ D)
    (hX : ∀ i, (z i : ℝ) = h * X i) (hq : 1 ≤ q)
    (hR : R ≤ q) (ht : ∀ i, |X i - (q * d i + a i)| ≤ R) (i : Fin (n+1)) :
    |(z i : ℝ)| ≤ (h : ℝ) * (3 * D * q) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  rw [hX, abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ |X i - (q * d i + a i)| + |q * d i + a i| := by
      simpa only [sub_add_cancel] using abs_add_le (X i - (q * d i + a i)) (q * d i + a i)
    _ ≤ R + (|q * d i| + |a i|) := add_le_add (ht _) (abs_add_le _ _)
    _ ≤ q + (q * D + D) := by
      rw [abs_mul, abs_of_nonneg hq0]
      exact add_le_add hR (add_le_add (mul_le_mul_of_nonneg_left (hd _) hq0) (ha _))
    _ ≤ _ := by nlinarith

private noncomputable def K (n : ℕ) (D δ : ℝ) := (3*D) ^ (1+δ) * (1+D)^n

private theorem trigger
    {h B q D β δ : ℝ} (hh : 0 < h) (hq : 0 < q) (hD : 0 < D)
    (ht : K n D δ * h ^ ((n : ℝ) + 2 + δ) * B ^ (n : ℝ) ≤ q ^ (β * n - 1 - δ)) :
    (h * (3 * D * q)) * (h * ((1+D) * (B * q ^ (-β)))) ^ n *
        h * (h * (3 * D * q)) ^ δ ≤ 1 := by
  have hi : (q ^ (-β)) ^ n = q ^ (-(β * n)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, neg_mul]
  have heq :
      (h * (3 * D * q)) * (h * ((1+D) * (B * q ^ (-β)))) ^ n *
          h * (h * (3 * D * q)) ^ δ =
      (K n D δ * h ^ ((n : ℝ) + 2 + δ) * B ^ (n : ℝ)) * q ^ (-(β * n - 1 - δ)) := by
    unfold K
    rw [Real.mul_rpow hh.le (by positivity), Real.mul_rpow (by positivity) hq.le]
    rw [mul_pow, mul_pow, mul_pow, hi]
    rw [Real.rpow_add (by positivity : 0 < 3 * D) 1 δ, Real.rpow_one,
        Real.rpow_add hh _ δ, Real.rpow_add hh _ 2, Real.rpow_two,
        Real.rpow_natCast, Real.rpow_natCast, show -(β * ↑n - 1 - δ) = 1 + δ + -(β * ↑n) by ring,
        Real.rpow_add hq _ (-(β * n)), Real.rpow_add hq 1 δ, Real.rpow_one]
    ring
  rw [heq, Real.rpow_neg hq.le, ← div_eq_mul_inv]
  exact (div_le_one (Real.rpow_pos_of_pos hq _)).2 ht

private theorem to_power {q C E h B x y : ℝ}
    (hC : 0 < C) (hE : 0 < E) (hh : 0 < h) (hB : 0 < B)
    (htr : C ^ (1 / E) * h ^ (x/E) * B ^ (y/E) ≤ q) :
    C * h ^ x * B ^ y ≤ q ^ E := by
  have hle := Real.rpow_le_rpow (by positivity) htr hE.le
  rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hC.le, ← Real.rpow_mul hh.le, ← Real.rpow_mul hB.le,
      div_mul_cancel₀ _ hE.ne', div_mul_cancel₀ _ hE.ne', div_mul_cancel₀ _ hE.ne',
      Real.rpow_one] at hle
  exact hle

/-- Uniform estimate with the full denominator exponent required by the height test. -/
theorem grid_bound (d a : Fin (n+1) → ℝ) (u : Fin n → ℝ)
    (β δ A D : ℝ) (hβ : 0 ≤ β) (hδ : 0 < δ) (hD : 1 ≤ D)
    (hE : 0 < β * n - 1 - δ)
    (hu : ∀ i : Fin n, d i.succ = u i * d 0)
    (hd : ∀ i, |d i| ≤ D) (ha : ∀ i, |a i| ≤ D) (huD : ∀ i, |u i| ≤ D)
    (input : RowInput d a u δ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (z : Fin (n+1) → ℤ) (X : Fin (n+1) → ℝ) (B q : ℝ),
      1 ≤ h → 1 ≤ B → 1 ≤ q → (∀ i, (z i : ℝ) = h * X i) →
      (∀ i, |X i - (q * d i + a i)| ≤ B * q ^ (-β)) →
      q ≤ C * (h : ℝ) ^ (((n : ℝ) + 2 + δ) / (β * n - 1 - δ)) *
          B ^ ((n : ℝ) / (β * n - 1 - δ)) := by
  let E := β * n - 1 - δ
  change 0 < E at hE
  have hD0 := lt_of_lt_of_le zero_lt_one hD
  have hK : 0 < K n D δ := by unfold K; positivity
  let C := max (max 1 (2*A)) (K n D δ ^ (1 / E))
  have hC : 1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hAC : 2*A ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC0 := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C, hC0, ?_⟩
  intro h z X B q hh hB hq hX ht
  have hhr : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 := lt_of_lt_of_le zero_lt_one hhr
  have hq0 := lt_of_lt_of_le zero_lt_one hq
  have hB0 := lt_of_lt_of_le zero_lt_one hB
  let p := ((n : ℝ) + 2 + δ) / E
  let t := (n : ℝ) / E
  have hp : 1 ≤ (h : ℝ) ^ p := Real.one_le_rpow hhr (by unfold p; positivity)
  have ht0 : 1 ≤ B ^ t := Real.one_le_rpow hB (by unfold t; positivity)
  have hCp : C ≤ C * (h : ℝ) ^ p := le_mul_of_one_le_right hC0.le hp
  have hCp1 := hC.trans hCp
  have hT : 1 / (1 + β) ≤ t := by
    apply (div_le_div_iff₀ (by positivity) hE).2
    unfold E
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hbpow := Real.rpow_le_rpow_of_exponent_le hB hT
  change q ≤ C * (h : ℝ) ^ p * B ^ t
  by_contra! hbig
  have hbq : B ^ (1 / (1 + β)) ≤ q :=
    hbpow.trans ((le_mul_of_one_le_left (by positivity) hCp1).trans hbig.le)
  have hR : B * q ^ (-β) ≤ q := by
    have hhq := Real.rpow_le_rpow (by positivity) hbq (by positivity : 0 ≤ 1 + β)
    rw [← Real.rpow_mul hB0.le, div_mul_cancel₀ _ (by positivity : (1:ℝ) + β ≠ 0),
        Real.rpow_one, Real.rpow_add hq0, Real.rpow_one] at hhq
    rw [Real.rpow_neg hq0.le, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).2 hhq
  have hpow : K n D δ * (h : ℝ) ^ ((n : ℝ) + 2 + δ) * B ^ (n : ℝ) ≤ q ^ E := by
    apply to_power hK hE hh0 hB0
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)) hbig.le
  let M := (h : ℝ) * (3 * D * q)
  have hM : (h : ℝ) ≤ M :=
    le_mul_of_one_le_right hh0.le (one_le_mul_of_one_le_of_one_le (by linarith) hq)
  have hM0 := hh0.trans_le hM
  have hz := coordinates hd ha hD hX hq hR ht
  have hf : (∏ i, |form a u z h i|) ≤ ((h : ℝ) * ((1+D) * (B * q ^ (-β)))) ^ n := by
    have hf' := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun (i : Fin n) _ => abs_nonneg (form a u z h i)) (fun i _ => residual hu huD hX ht i)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hf'
  have test : |(z 0 : ℝ)| * (∏ i, |form a u z h i|) * h * M ^ δ ≤ 1 := by
    refine le_trans ?_ (trigger hh0 hq0 hD0 hpow)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (hz 0) hf (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM0.le) hh0.le)
      (Real.rpow_pos_of_pos hM0 _).le
  obtain ⟨l, c, eq, pairing, size, shift⟩ := input h z M hh hM hz test
  have plane : (∑ i, l i * X i) = c := by
    apply mul_right_cancel₀ hh0.ne'
    rw [Finset.sum_mul, ← eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [hX]
    ring
  have hb := AffineRays.SubspaceTubes.one_shot_hyperplane_cutoff hq hβ hB0.le
    zero_lt_one ht plane pairing
  rw [div_one, div_one] at hb
  apply hbig.not_ge
  refine hb.trans (max_le ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left shift (by norm_num : (0:ℝ) ≤ 2)).trans
      ((hAC.trans hCp).trans (le_mul_of_one_le_right (by positivity) ht0))
  · have l0 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (l i))
    have lC := (mul_le_mul_of_nonneg_left size (by norm_num : (0:ℝ) ≤ 2)).trans hAC
    have lpow := Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right lC hB0.le)
      (by positivity : 0 ≤ 1 / (1 + β))
    rw [Real.mul_rpow hC0.le hB0.le] at lpow
    have cs : C ^ (1 / (1 + β)) ≤ C := by
      exact (Real.rpow_le_rpow_of_exponent_le hC (div_le_one_of_le₀ (by linarith)
        (by positivity : 0 ≤ 1 + β))).trans_eq (Real.rpow_one _)
    exact lpow.trans (mul_le_mul (cs.trans hCp) hbpow (by positivity) (by positivity))

#print axioms grid_bound

/-- Discharge the row normalization and uniform bounds from any fixed finite
list of integral rows transverse to d on the small-product locus. -/
theorem from_short_rows (d a : Fin (n+1) → ℝ) (u : Fin n → ℝ) (δ : ℝ)
    (S : Finset ((Fin (n+1) → ℤ) × ℤ))
    (transverse : ∀ r ∈ S, (∑ i, (r.1 i : ℝ) * d i) ≠ 0)
    (cover : ∀ (h : ℕ) (z : Fin (n+1) → ℤ) (M : ℝ),
      1 ≤ h → (h : ℝ) ≤ M → (∀ i, |(z i : ℝ)| ≤ M) →
      |(z 0 : ℝ)| * (∏ i, |form a u z h i|) * h * M ^ δ ≤ 1 →
      ∃ r ∈ S, (∑ i, r.1 i * z i) = r.2 * h) :
    ∃ A, RowInput d a u δ A := by
  let dot := fun r : (Fin (n+1) → ℤ) × ℤ => ∑ i, (r.1 i : ℝ) * d i
  let L := fun (r : (Fin (n+1) → ℤ) × ℤ) (i : Fin (n+1)) => (dot r)⁻¹ * r.1 i
  let c := fun r : (Fin (n+1) → ℤ) × ℤ => (dot r)⁻¹ * r.2
  let f := fun r => (∑ i, |L r i|) + |(∑ i, L r i * a i) - c r|
  have hf (r) : 0 ≤ f r := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  refine ⟨∑ r ∈ S, f r, ?_⟩
  intro h z M hh hm hz test
  obtain ⟨r, hr, he⟩ := cover h z M hh hm hz test
  have hsum : f r ≤ ∑ r ∈ S, f r := Finset.single_le_sum (fun r _ => hf r) hr
  refine ⟨L r, c r, ?_, ?_, ?_, ?_⟩
  · have he' : (∑ i, (r.1 i : ℝ) * z i) = (r.2 : ℝ) * h := by exact_mod_cast he
    unfold L c
    simp only [mul_assoc, ← Finset.mul_sum, he']
  · have hn : dot r ≠ 0 := transverse r hr
    unfold L
    simp only [mul_assoc, ← Finset.mul_sum]
    change 1 ≤ |(dot r)⁻¹ * dot r|
    rw [inv_mul_cancel₀ hn, abs_one]
  · exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) hsum
  · exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hsum

#print axioms from_short_rows
end GridTube
