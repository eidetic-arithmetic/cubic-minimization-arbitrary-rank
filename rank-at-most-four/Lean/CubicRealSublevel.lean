import CubicCompactInequality

namespace CubicRealSublevel
open CubicPolyhedra CubicIntegerJets CubicIntegralChart CubicDeformedBox CubicCompactInequality
variable {n : ℕ}

def pad : Monomial n → Monomial (n+1)
  | .constant => .cubic 0 0 0
  | .linear i => .cubic i.succ 0 0
  | .quadratic i j => .cubic i.succ j.succ 0
  | .cubic i j k => .cubic i.succ j.succ k.succ

def homogenize (f : Input n) : Input (n+1) := f.map (fun t => (t.1,pad t.2))

theorem mass_homogenize (f : Input n) : CubicPolarChart.mass (homogenize f)=CubicPolarChart.mass f := by
  simp [homogenize,CubicPolarChart.mass,List.map_map,Function.comp_def]

theorem rescale (f : Input n) (v : V (n+1)) (p : 0 < v 0) :
    value (homogenize f) v=(v 0)^3*value f (fun i => v i.succ/v 0) := by
  have mon (m : Monomial n) : power (exponent (pad m)) v=(v 0)^3*power (exponent m) (fun i => v i.succ/v 0) := by
    have one (u : V n) : power 0 u=1 := by simp [power]
    cases m <;> simp only [pad,exponent,CubicMomentRows.power_add,CubicMomentRows.power_axis,one,pow_one,mul_one] 
    all_goals try field_simp [p.ne']
    all_goals ring
  induction f with
  | nil => simp [value,eval,sparse,homogenize]
  | cons t f ih =>
    have one : ∀ (h : Input n) (t : ℤ × Monomial n) (x : V n),value (t::h) x=(t.1:ℝ)*power (exponent t.2) x+value h x := by
      intros; rfl
    have one' : ∀ (h : Input (n+1)) (t : ℤ × Monomial (n+1)) (x : V (n+1)),value (t::h) x=(t.1:ℝ)*power (exponent t.2) x+value h x := by
      intros; rfl
    change value ((t.1,pad t.2)::homogenize f) v=_
    rw [one',one,ih]; dsimp only; rw [mon]; ring

def Bounded (f : Input n) : Prop := ∃ M : ℝ,∀ x : V n,(∀ i,0≤x i) → value f x≤0 → ∀ i,x i≤M

theorem cap_pos (m : ℕ) (M : ℤ) : 0 < (cap m M:ℝ)+1 := by
  have b : 0≤cap m M := by unfold cap CubicPencilHeight.cap; positivity
  exact_mod_cast (show (0:ℤ)<cap m M+1 by omega)

/-- A qualitative real bound yields a uniform, explicit cutoff for the
entire orthant sublevel. Its size is independent of the supplied bound. -/
theorem cutoff (f : Input n) (bounded : Bounded f) (x : V n) (nn : ∀ i,0≤x i) (low : value f x≤0) (i : Fin n) :
    x i≤(cap (n+1) (CubicPolarChart.mass f):ℝ)+1 := by
  obtain ⟨j,_,largest⟩ := Finset.exists_max_image Finset.univ x ⟨i,Finset.mem_univ _⟩
  let R := x j
  have mx (k) : x k≤R := largest k (Finset.mem_univ _)
  have cp := cap_pos (n+1) (CubicPolarChart.mass f)
  have c0 : 0≤(cap (n+1) (CubicPolarChart.mass f):ℝ) := by
    unfold cap CubicPencilHeight.cap; positivity
  by_cases small : R≤1
  · exact (mx i).trans (by linarith)
  have R1 : 1≤R := le_of_not_ge small
  have Rp : 0 < R := zero_lt_one.trans_le R1
  let v : V (n+1) := Fin.cons (1/R) (fun k => x k/R)
  have z : v 0=1/R := rfl
  have s (k : Fin n) : v k.succ=x k/R := by simp [v]
  have cube : v∈box (n+1) := by
    constructor
    · intro k; induction k using Fin.cases with
      | zero => rw [z]; positivity
      | succ k => rw [s]; exact div_nonneg (nn k) Rp.le
    · intro k; induction k using Fin.cases with
      | zero => rw [z]; exact (div_le_one Rp).mpr R1
      | succ k => rw [s]; exact (div_le_one Rp).mpr (mx k)
  have side : v j.succ=1 := by rw [s]; exact div_self Rp.ne'
  have vp : 0 < v 0 := by rw [z]; positivity
  have back (k : Fin n) : v k.succ/v 0=x k := by rw [s,z]; field_simp
  have sub : value (homogenize f) v≤0 := by rw [rescale f v vp]; simp only [back]; exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg vp.le 3) low
  obtain ⟨M,hM⟩ := bounded
  let U := max 1 M
  have up : 0 < U := zero_lt_one.trans_le (le_max_left ..)
  have sep : ∃ r : ℝ,0 < r ∧ ∀ u∈box (n+1),u j.succ=1 → value (homogenize f) u≤0 → 0 < u 0 → r≤u 0 := by
    refine ⟨1/U,one_div_pos.mpr up,?_⟩
    intro u hu uj h uz
    rw [rescale f u uz] at h
    have h' := nonpos_of_mul_nonpos_right h (pow_pos uz 3)
    have bound := hM _ (fun k => div_nonneg (hu.1 k.succ) uz.le) h' j
    rw [uj] at bound
    have bound' := (div_le_iff₀ uz).mp (bound.trans (le_max_right 1 M))
    exact (div_le_iff₀ up).mpr (by simpa [mul_comm] using bound')
  have floor := positive_coordinate (homogenize f) j.succ 0 v sep cube side sub vp
  rw [mass_homogenize,z] at floor
  exact (mx i).trans (lt_of_one_div_lt_one_div cp floor).le

/-- Uniform dimension bound for the companion determinant in at most four
affine coordinates. -/
def dimensionBound : ℕ := 2*128^31
def bitWidth (S : ℕ) := let D := dimensionBound; D*(D+2*S+19)+1

theorem determinant_bits (ι : Type) [Fintype ι] (h : ℤ) (B : ℕ) (nonneg : 0≤h) (size : h≤(2:ℤ)^B) :
    CubicPencilHeight.cap ι h+1≤(2:ℤ)^(Fintype.card ι*(Fintype.card ι+B+2)+1) := by
  let D := Fintype.card ι
  have fac : (D.factorial:ℤ) ≤ (2:ℤ)^(D*D) := by
    have d : D≤2^D := Nat.lt_two_pow_self.le
    exact_mod_cast D.factorial_le_pow.trans ((Nat.pow_le_pow_left d D).trans_eq (pow_mul 2 D D).symm)
  have a : (3:ℤ)^D≤(2:ℤ)^(2*D) := by rw [pow_mul]; exact pow_le_pow_left₀ (by decide) (by decide) _
  have b : h^D≤(2:ℤ)^(B*D) := by rw [pow_mul]; exact pow_le_pow_left₀ nonneg size _
  have c := mul_le_mul (mul_le_mul fac a (by positivity) (by positivity)) b (pow_nonneg nonneg _) (by positivity)
  rw [←pow_add,←pow_add,show D*D+2*D+B*D=D*(D+B+2) by ring] at c
  have one : 1≤(2:ℤ)^(D*(D+B+2)) := one_le_pow₀ (by decide)
  change (D.factorial:ℤ)*3^D*h^D+1≤(2:ℤ)^(D*(D+B+2)+1)
  rw [pow_succ]; omega

theorem cap_bits (n : ℕ) (hn : n≤4) (M : ℤ) (nn : 0≤M) (S : ℕ) (mass : M≤(2:ℤ)^S) :
    cap (n+1) M+1≤(2:ℤ)^bitWidth S := by
  let k := n+1
  let m := dim k
  let D := Fintype.card (CubicQuarticPenalty.I m)
  have k5 : k≤5 := by dsimp [k]; omega
  have md : m≤31 := by
    have eq : m=k+(k*k+1) := by simp [m,dim,Label]
    rw [eq]; nlinarith [Nat.mul_le_mul k5 k5]
  have count (a : ℕ) : Fintype.card (CubicMomentRows.Id a)≤(4*a+4)^a := by
    apply (Fintype.card_subtype_le _).trans; simp [CubicMomentRows.bound]
  have count' (a : ℕ) : Fintype.card (CubicQuarticPenalty.I a)≤2*(4*a+4)^a := by
    simp only [CubicQuarticPenalty.I,Fintype.card_sum,two_mul]; exact Nat.add_le_add (count a) (count a)
  have Dsmall : D≤dimensionBound := by
    apply (count' m).trans; apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by omega : 4*m+4≤128) _).trans (Nat.pow_le_pow_right (by decide) md)
  let X := 2*M+3+2*(k:ℤ)^2
  have X0 : 0≤X := by dsimp [X]; positivity
  have one : 1≤(2:ℤ)^S := one_le_pow₀ (by decide)
  have kk : (k:ℤ)^2≤25 := by exact_mod_cast (show k^2≤25 from Nat.pow_le_pow_left k5 2)
  have Xb : X≤(2:ℤ)^(S+6) := by dsimp [X]; rw [pow_add]; norm_num; omega
  have xb := pow_le_pow_left₀ X0 Xb 2
  rw [←pow_mul] at xb
  have hi : 8+8*X^2≤(2:ℤ)^(2*S+17) := by
    have E : 2*S+17=(S+6)*2+5 := by omega
    rw [E,pow_add]; norm_num
    have := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=(S+6)*2); omega
  have z := determinant_bits (CubicQuarticPenalty.I m) (8+8*X^2) _ (by positivity) hi
  apply z.trans (pow_le_pow_right₀ (by decide) _)
  change D*(D+(2*S+17)+2)+1≤dimensionBound*(dimensionBound+2*S+19)+1
  exact Nat.add_le_add_right (Nat.mul_le_mul Dsmall (by omega)) 1

theorem bounded_bits (f : Input n) (hn : n≤4) (S : ℕ) (mass : CubicPolarChart.mass f≤(2:ℤ)^S)
    (b : Bounded f) (x : V n) (nn : ∀ i,0≤x i) (hit : value f x≤0) (i : Fin n) :
    x i≤(2:ℝ)^bitWidth S := by
  apply (cutoff f b x nn hit i).trans
  exact_mod_cast cap_bits n hn _ (CubicPolarChart.mass_nonneg f) S mass

end CubicRealSublevel
