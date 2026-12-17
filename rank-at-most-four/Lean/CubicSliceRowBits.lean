import CubicRawWitnessBudget
import CubicNormPolyhedron

namespace CubicSliceRowBits
open CubicNormCertificates CubicCertificateLattice CubicPolyhedra RationalProjection CubicNormPolyhedron
open CubicSmallFeasibleCells CubicRawWitnessBudget CubicRawBitInput
open scoped Matrix

structure Small (q : ℚ) (s : ℕ) : Prop where
  num : |q.num|≤(2:ℤ)^s
  den : (q.den:ℤ)≤(2:ℤ)^s

theorem Small.mono {q : ℚ} {s t : ℕ} (h : Small q s) (st : s≤t) : Small q t :=
  let eq := pow_le_pow_right₀ (by decide : 1≤(2:ℤ)) st
  ⟨h.num.trans eq,h.den.trans eq⟩
theorem Small.int {s : ℕ} (z : ℤ) (h : |z|≤(2:ℤ)^s) : Small (z:ℚ) s := by
  constructor
  · simpa using h
  · simpa using one_le_pow₀ (by decide : 1≤(2:ℤ)) (n:=s)
theorem Small.neg {q : ℚ} {s : ℕ} (h : Small q s) : Small (-q) s :=
  ⟨by simpa using h.num,by simpa using h.den⟩

theorem quotient {s : ℕ} (z d : ℤ) (hd : d≠0)
    (hz : |z|≤(2:ℤ)^s) (dd : |d|≤(2:ℤ)^s) : Small ((z:ℚ)/d) s := by
  let q := (z:ℚ)/d
  obtain ⟨m,hm,dm⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den z hd
  change z=m*q.num at hm; change d=m*(q.den:ℤ) at dm
  have nz : m≠0 := fun e => hd (by simpa [e] using dm)
  have le := Int.one_le_abs nz
  rw [hm,abs_mul] at hz; rw [dm,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at dd
  exact ⟨(by simpa using mul_le_mul_of_nonneg_right le (abs_nonneg q.num) : |q.num|≤|m| *|q.num|).trans hz,
    (by simpa using mul_le_mul_of_nonneg_right le (Int.natCast_nonneg q.den) : (q.den:ℤ)≤|m| *(q.den:ℤ)).trans dd⟩

theorem Small.times {p q : ℚ} {s t : ℕ} (h : Small p s) (g : Small q t) :
    Small (p*q) (s+t) := by
  have pos (v : ℚ) : 0<(v.den:ℤ) := by exact_mod_cast v.den_pos
  have e : p*q=((p.num*q.num:ℤ):ℚ)/((p.den:ℤ)*(q.den:ℤ):ℤ) := by
    push_cast; rw [←div_mul_div_comm,Rat.num_div_den,Rat.num_div_den]
  rw [e]; apply quotient _ _ (mul_ne_zero (pos p).ne' (pos q).ne')
  · rw [abs_mul,pow_add]; exact mul_le_mul h.num g.num (abs_nonneg _) (by positivity)
  · rw [abs_of_pos (mul_pos (pos p) (pos q)),pow_add]; exact mul_le_mul h.den g.den (pos q).le (by positivity)

theorem Small.plus {p q : ℚ} {s t : ℕ} (h : Small p s) (g : Small q t) :
    Small (p+q) (s+t+1) := by
  have pos (v : ℚ) : 0<(v.den:ℤ) := by exact_mod_cast v.den_pos
  rw [Rat.add_num_den,Rat.divInt_eq_div]; apply quotient _ _ (mul_ne_zero (pos p).ne' (pos q).ne')
  · apply (abs_add _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (pos p),abs_of_pos (pos q),pow_succ,pow_add]
    have a := mul_le_mul h.num g.den (pos q).le (show 0≤(2:ℤ)^s by positivity)
    have b := mul_le_mul h.den g.num (abs_nonneg _) (show 0≤(2:ℤ)^s by positivity)
    linarith only [a,b]
  · rw [abs_of_pos (mul_pos (pos p) (pos q)),pow_succ,pow_add]
    have u := mul_le_mul h.den g.den (pos q).le (show 0≤(2:ℤ)^s by positivity)
    linarith only [u,mul_nonneg (pos p).le (pos q).le]

theorem sum_width {ι} [DecidableEq ι] (I : Finset ι) (u : ι → ℚ) (s : ℕ) (h : ∀ i∈I,Small (u i) s) :
    Small (∑ i∈I,u i) (I.card*(s+1)) := by
  induction I using Finset.induction_on with
  | empty => simpa using Small.int (s:=0) 0 (by decide)
  | @insert a I fresh ih =>
    rw [Finset.sum_insert fresh,Finset.card_insert_of_not_mem fresh]
    have add := (h a (Finset.mem_insert_self ..)).plus (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    convert add using 1; ring

abbrev RowSmall {n} (r : Inequality n) (s : ℕ) := Small r.rhs s ∧ ∀ i,Small (r.coeff i) s
def nextWidth (n L S : ℕ) := L+n*(L+S+1)+1

theorem preRow_bits {m n} (r : Inequality n) (B : Matrix (Fin n) (Fin m) ℚ) (p : Fin n → ℚ)
    (L S : ℕ) (hr : RowSmall r L) (hB : ∀ i j,Small (B i j) S) (hp : ∀ i,Small (p i) S) :
    RowSmall (preRow B p r) (nextWidth n L S) := by
  have linear (v : Fin n → ℚ) (h : ∀ i,Small (v i) S) : Small (dot r.coeff v) (n*(L+S+1)) := by
    simpa only [dot,Finset.card_univ,Fintype.card_fin] using
      sum_width Finset.univ (fun i => r.coeff i*v i) _ (fun i _ => (hr.2 i).times (h i))
  constructor
  · change Small (r.rhs-dot r.coeff p) _
    rw [sub_eq_add_neg]; exact hr.1.plus (linear p hp).neg
  · intro j; exact (linear (fun i => B i j) (fun i => hB i j)).mono (by unfold nextWidth; omega)

theorem adjugate_bits (A : Mat) (s : ℕ) (h : ∀ i j,|A i j|≤(2:ℤ)^s) :
    ∀ i j,|A.adjugate i j|≤(2:ℤ)^(2*s+1) := by
  have prod (i j k l) : |A i j*A k l|≤(2:ℤ)^s*(2:ℤ)^s := by
    rw [abs_mul]; exact mul_le_mul (h i j) (h k l) (abs_nonneg _) (by positivity)
  have sub (i j k l i' j' k' l') : |A i j*A k l-A i' j'*A k' l'|≤(2:ℤ)^(2*s+1) := by
    apply (abs_sub _ _).trans
    rw [pow_succ,two_mul,pow_add]; linarith only [prod i j k l,prod i' j' k' l']
  intro i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Matrix.det_fin_two]
  exact sub _ _ _ _ _ _ _ _

theorem inverse_bits (A : Mat) (nz : A.det≠0) (s : ℕ) (ha : ∀ i j,|A i j|≤(2:ℤ)^s) :
    ∀ i j,Small (backward A i j) (3*s+3) := by
  have adj := adjugate_bits A s ha
  have det := CubicTranslationHeight.det_bound A (by positivity) ha
  intro i j
  change Small ((A.det:ℚ)⁻¹*(A.adjugate i j:ℤ)) _
  rw [mul_comm,←div_eq_mul_inv]; apply quotient _ _ nz
  · exact (adj i j).trans (pow_le_pow_right₀ (by decide) (by omega))
  · apply det.trans; rw [pow_add,Nat.mul_comm 3 s,pow_mul]; norm_num
    linarith only [pow_pos (pow_pos (by decide : (0:ℤ)<2) s) 3]

def sliceWidth (n L S : ℕ) := nextWidth 3 (nextWidth n L S) (12*(S+1)+1)
theorem slice_width {n} (P : List (Inequality n)) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (A : Mat) (off : Vec) (det : A.det≠0) (S L : ℕ)
    (rows : ∀ r∈P,RowSmall r L) (sp : ∀ i,|p i|≤(2:ℤ)^S) (sb : ∀ i j,|B i j|≤(2:ℤ)^S)
    (sa : ∀ i j,|A i j|≤(2:ℤ)^S) (soff : ∀ i,|off i|≤(2:ℤ)^S) :
    ∀ r∈sliceRows A off p B P,RowSmall r (sliceWidth n L S) := by
  intro row mem; unfold sliceRows at mem; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  have pre := preRow_bits r (B.map (Int.castRingHom ℚ)) (rational p) L S (rows _ hr)
    (fun i j => Small.int _ (sb i j)) (fun i => Small.int _ (sp i))
  have inv := inverse_bits A det S sa
  apply preRow_bits _ _ _ _ _ pre
  · intro i j; exact (inv i j).mono (by omega)
  · intro i; apply Small.neg
    have sum := sum_width Finset.univ (fun j => backward A i j*(off j:ℚ)) _
      (fun j _ => (inv i j).times (Small.int _ (soff j)))
    simp only [Finset.card_univ,Fintype.card_fin] at sum
    exact sum.mono (by omega)

theorem Small.bits {q s} (h : Small q s) : ratBits q≤2*(s+1) := by
  have n : q.num.natAbs≤2^s := by
    have e := h.num; rw [←Int.natCast_natAbs] at e; exact_mod_cast e
  have d : q.den≤2^s := by exact_mod_cast h.den
  have hi := Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self s)
  unfold ratBits
  have a := Nat.size_le.mpr (n.trans_lt hi)
  have b := Nat.size_le.mpr (d.trans_lt hi)
  omega

theorem payload_le (r : Inequality 3) (s : ℕ) (h : RowSmall r s) : payload (packed r)≤8*(s+1) := by
  have part (i : Fin 4) : ratBits (packed r i)≤2*(s+1) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.1.neg.bits
    · exact (h.2 j).bits
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => part i)
  change payload (packed r)≤_ at all
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at all
  omega

theorem raw_rows {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ) :
    ∀ r∈P,RowSmall r (inputBits P f t) := by
  have rows := (fields P f t _ (le_refl _)).2.1
  have fromFits {q s} (h : fits s q) : Small q s := by
    constructor
    · rw [←Int.natCast_natAbs]; exact_mod_cast h.1.le
    · exact_mod_cast h.2.le
  intro r hr; exact ⟨fromFits (rows r hr).1,fun i => fromFits ((rows r hr).2 i)⟩

end CubicSliceRowBits
