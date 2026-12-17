import CubicIntegralDrift
import CubicRawWitnessBudget

namespace CubicRawDriftChart
open CubicNormCertificates CubicCertificateLattice CubicOrderBalance CubicNormPolyhedron
open CubicIntegralDrift CubicDenseCertificates CubicPolyhedra RationalProjection
open CubicSmallFeasibleCells OneRecessionDirection
open scoped Matrix

def clearRow (r : Inequality 3) : Vec × ℤ :=
  (fun i => homogeneousRow r i.succ,-homogeneousRow r 0)

private theorem factor_pos (r : Inequality 3) : 0<denominator (packed r) :=
  Finset.prod_pos (fun i _ => (packed r i).den_pos)
private theorem coeff_eq (r : Inequality 3) (i : Fin 3) :
    ((clearRow r).1 i:ℚ)=r.coeff i*(denominator (packed r):ℚ) := by
  simpa [clearRow,homogeneousRow,packed] using integral_eq (packed r) i.succ
private theorem rhs_eq (r : Inequality 3) :
    ((clearRow r).2:ℚ)=r.rhs*(denominator (packed r):ℚ) := by
  have eq := integral_eq (packed r) 0
  simpa [clearRow,homogeneousRow,packed] using congrArg Neg.neg eq

theorem row_iff (r : Inequality 3) (z : Vec) :
    (clearRow r).1 ⬝ᵥ z≤(clearRow r).2 ↔ dot r.coeff (rational z)≤r.rhs := by
  have obs : (((clearRow r).1 ⬝ᵥ z:ℤ):ℚ)=dot r.coeff (rational z)*(denominator (packed r):ℚ) := by
    simp [dotProduct,dot,rational,coeff_eq,Finset.sum_mul,mul_right_comm]
  have p : (0:ℚ)<denominator (packed r) := by exact_mod_cast factor_pos r
  rw [←mul_le_mul_iff_of_pos_right p,←rhs_eq,←obs]; exact_mod_cast Iff.rfl

theorem row_faces (r : Inequality 3) (u v : ℝ) (h : along r.coeff u v<0 ∨ (r.coeff=0 ∧ 0≤r.rhs)) :
    along (fun i => ((clearRow r).1 i:ℚ)) u v<0 ∨ ((clearRow r).1=0 ∧ 0≤(clearRow r).2) := by
  have sc : along (fun i => ((clearRow r).1 i:ℚ)) u v = along r.coeff u v*(denominator (packed r):ℝ) := by
    simp [along,coeff_eq,Finset.sum_mul,mul_right_comm]
  rcases h with h|⟨z,p⟩
  · exact Or.inl (sc.trans_lt (mul_neg_of_neg_of_pos h (by exact_mod_cast factor_pos r)))
  · right; constructor
    · ext i; have a := coeff_eq r i; rw [z] at a; simp at a; exact a
    · have e := rhs_eq r
      exact_mod_cast (show (0:ℚ)≤((clearRow r).2:ℚ) by rw [e]; positivity)

theorem row_size (r : Inequality 3) (S : ℕ) (sz : payload (packed r)≤S) :
    (∀ i,|(clearRow r).1 i|≤(2:ℤ)^S) ∧ |(clearRow r).2|≤(2:ℤ)^S := by
  have cap (j) := (cleared_height r j).trans (pow_le_pow_right₀ (by norm_num) sz)
  exact ⟨fun i => cap i.succ,by simpa [clearRow] using cap 0⟩

theorem ambient_size {n} (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) (y : Vec) (S J : ℕ)
    (sp : ∀ i,|p i|≤(2:ℤ)^S) (sb : ∀ i j,|B i j|≤(2:ℤ)^S)
    (sy : ∀ j,(y j).natAbs.size≤J) :
    ∀ i,((p+B.mulVec y) i).natAbs.size≤S+J+3 := by
  have yy (i) : |y i|≤(2:ℤ)^J := by rw [←Int.natCast_natAbs]; exact_mod_cast (Nat.size_le.mp (sy i)).le
  have poweq : (2:ℤ)^(S+J)=(2:ℤ)^S*2^J := pow_add .. 
  intro i
  have term (j) : |B i j*y j|≤(2:ℤ)^(S+J) := by
    rw [poweq,abs_mul]; exact mul_le_mul (sb i j) (yy j) (abs_nonneg _) (by positivity)
  have sm := (Finset.abs_sum_le_sum_abs (fun j => B i j*y j) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => term j))
  have hh := (abs_add (p i) (B.mulVec y i)).trans (add_le_add (sp i) sm)
  have lo := pow_le_pow_right₀ (by norm_num : 1≤(2:ℤ)) (show S≤S+J by omega)
  change |(p+B.mulVec y) i|≤(2:ℤ)^S+∑ _j : Fin 3,(2:ℤ)^(S+J) at hh
  rw [Fin.sum_univ_three,←Int.natCast_natAbs] at hh
  apply Nat.size_le.mpr
  have val : (((p+B.mulVec y) i).natAbs:ℤ)<(2:ℤ)^(S+J+3) := by
    rw [pow_add,show (2:ℤ)^3=8 by decide]; linarith only [hh,lo,pow_pos (by decide : (0:ℤ)<2) (S+J)]
  exact_mod_cast val

/-- Actual raw Type A witness of a negative-drift chart in an ambient rational
polyhedron. Its size is controlled by the chart and the original binary data.
The identity and strict feasibility are explicitly the chart hypotheses. -/
theorem raw {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ)
    (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (A : Mat) (off h : Vec) (det : A.det≠0)
    (S : ℕ) (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (hA : ∀ i j,|A i j|≤(2:ℤ)^S) (ho : ∀ i,|off i|≤(2:ℤ)^S) (hs : ∀ i,|h i|≤(2:ℤ)^S)
    (sp : ∀ i,|p i|≤(2:ℤ)^S) (sb : ∀ i j,|B i j|≤(2:ℤ)^S)
    (size : ∀ r∈sliceRows A off p B P,payload (packed r)≤S)
    (faces : Faces (sliceRows A off p B P) u v) (neg : along (fun i => (h i:ℚ)) u v<0)
    (κ q : ℝ) (kp : 0≤κ) (ks : κ≤(2:ℝ)^S) (qc : q≤(2:ℝ)^S) (tc : -(2:ℝ)^S≤(t:ℝ))
    (id : ∀ y : Vec, let z := off+A.mulVec y
      (evaluate f (p+B.mulVec y):ℝ)=κ*((orderNorm a b c).val z:ℝ)+(h ⬝ᵥ z:ℤ)+q)
    (rank4 : rank P≤4) :
    ∃ x : Point n, let L := CubicRawWitnessBudget.inputBits P f t
      let W := L+S+970*(S+12)+4
      (∀ i,(x i).natAbs.size≤W) ∧ inPoly P (rational x) ∧ evaluate f x≤t ∧
      (CubicRawBitInput.run f P x t W).1=true ∧
      (CubicRawBitInput.run f P x t W).2≤(L+6)*CubicBitThreshold.localBudget (L+6) W := by
  let rs := sliceRows A off p B P
  obtain ⟨y,inRows,value,bits⟩ := short_parameters σ S ha hb hc A det hA off h ho hs neg (rs.map clearRow)
    (by intro r hr; obtain ⟨r0,mem,rfl⟩ := List.mem_map.mp hr
        obtain ⟨one,two⟩ := row_size r0 S (size _ mem)
        exact ⟨one,two,row_faces _ _ _ (faces _ mem)⟩) κ q (t:ℝ) kp ks qc tc
  let x := p+B.mulVec y
  let L := CubicRawWitnessBudget.inputBits P f t
  let W := L+S+970*(S+12)+4
  have feasible : inPoly P (rational x) := (slice_spec A off p B P det y).mp <| fun r hr =>
    (row_iff r _).mp (inRows _ (List.mem_map_of_mem (f:=clearRow) hr))
  have val : evaluate f x≤t := by exact_mod_cast ((id y).trans_le value)
  have xb (i) : (x i).natAbs.size≤W := by
    have h := ambient_size p B y S _ sp sb bits i
    change (x i).natAbs.size≤_ at h; dsimp [W]; omega
  have ok := CubicRawWitnessBudget.gates P f t x W rank4 (by dsimp [W,L]; omega) (fun i => Nat.size_le.mp (xb i))
  exact ⟨x,xb,feasible,val,ok.1.mpr ⟨feasible,val⟩,ok.2⟩

end CubicRawDriftChart
