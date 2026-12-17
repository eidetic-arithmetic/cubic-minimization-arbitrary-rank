import CubicMomentPencil

namespace CubicBoxHeight
open CubicDeformedBox CubicMomentRows CubicMomentPencil CubicPencilHeight Filter
open scoped BigOperators Topology
variable {n : ℕ}

def heightCap (p : Terms n) := cap (Id n) (2+6*weight p)
theorem cap_nonneg (p : Terms n) : 0 ≤ heightCap p := by
  have := weight_nonneg p; unfold heightCap cap; positivity

/-- The gap is uniform over the active faces of the box and requires only
the number of variables and the sum of the absolute input coefficients. -/
theorem minimum_gap (p : Terms n) (hc : ∀ s∈p, degree s.2≤3)
    (a : V n) (ha : a∈box n) (ma : IsMinOn (eval p) (box n) a) (nz : eval p a≠0) :
    1/((heightCap p:ℝ)+1) < |eval p a| := by
  obtain ⟨b,hb,mb,points⟩ := approximation p
  have equal : eval p b=eval p a := le_antisymm (mb ha) (ma hb)
  choose x hx rel lo hi using fun m : ℕ => points ((m:ℝ)+1) (by positivity)
  have limit : Tendsto (fun m => eval p (x m)) atTop (𝓝 (eval p b)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ lo hi
    have h := (tendsto_const_nhds (x:=(n:ℝ)/4)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have h' : Tendsto (fun m : ℕ => (n:ℝ)/(4*((m:ℝ)+1))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm] using h
    simpa using (tendsto_const_nhds (x:=eval p b)).add h'
  rw [equal] at limit
  exact limiting_gap (pencil p) _ (by have := weight_nonneg p; linarith) (entry_bound p hc)
    ⟨0,_,regular p hc⟩ _ _ nz limit (fun m => on_relations p hc _ _ (rel m))

private theorem monomial_error (x y : V n) (hx : x∈box n) (hy : y∈box n)
    (d : ℝ) (hd : 0≤d) (close : ∀ i,|x i-y i|≤d) (e : Exponent n) :
    |power e x-power e y| ≤ (degree e:ℝ)*d := by
  have ax (i : Fin n) : |x i| ≤ 1 := by rw [abs_of_nonneg (hx.1 i)]; exact hx.2 i
  have ay (i : Fin n) : |y i| ≤ 1 := by rw [abs_of_nonneg (hy.1 i)]; exact hy.2 i
  have factor (i : Fin n) : |(x i)^(e i)-(y i)^(e i)| ≤ (e i:ℝ)*d := by
    apply (abs_pow_sub_pow_le (x i) (y i) (e i)).trans
    calc
      _ ≤ d*(e i:ℝ)*1 := by gcongr; exact close i; exact pow_le_one₀ (le_trans (abs_nonneg _) (le_max_left _ _)) (max_le (ax i) (ay i))
      _ = _ := by ring
  have estimate (s : Finset (Fin n)) :
      |(∏ i∈s,(x i)^(e i))-(∏ i∈s,(y i)^(e i))| ≤ (∑ i∈s,(e i:ℝ))*d := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      simp only [Finset.prod_insert his,Finset.sum_insert his,add_mul]
      let X := ∏ j∈s,(x j)^(e j)
      let Y := ∏ j∈s,(y j)^(e j)
      have by' : |Y| ≤ 1 := by
        rw [show |Y|=∏ j∈s,|y j|^(e j) by simp [Y,Finset.abs_prod]]
        exact Finset.prod_le_one (fun _ _ => by positivity) (fun j _ => pow_le_one₀ (abs_nonneg _) (ay j))
      have bx : |(x i)^(e i)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (ax i)
      change |(x i)^(e i)*X-(y i)^(e i)*Y| ≤ _
      rw [show (x i)^(e i)*X-(y i)^(e i)*Y=((x i)^(e i)-(y i)^(e i))*Y+(x i)^(e i)*(X-Y) by ring]
      apply (abs_add_le _ _).trans
      simp only [abs_mul]
      exact add_le_add ((mul_le_mul (factor i) by' (abs_nonneg _) (by positivity)).trans_eq (mul_one _))
        ((mul_le_mul bx ih (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  simpa [power,degree] using estimate Finset.univ

theorem error_bound (p : Terms n) (hc : ∀ s∈p,degree s.2≤3) (x y : V n) (hx : x∈box n) (hy : y∈box n)
    (d : ℝ) (hd : 0≤d) (close : ∀ i,|x i-y i|≤d) :
    |eval p x-eval p y| ≤ (weight p:ℝ)*(3*d) := by
  have eq : eval p x-eval p y=score p (fun e => power e x-power e y) := by
    induction p with
    | nil => simp [eval,score]
    | cons s p ih =>
      change ((s.1:ℝ)*power s.2 x+eval p x)-((s.1:ℝ)*power s.2 y+eval p y)= (s.1:ℝ)*(power s.2 x-power s.2 y)+score p (fun e => power e x-power e y)
      rw [←ih (fun t ht => hc t (List.mem_cons_of_mem _ ht))]; ring
  rw [eq]; apply score_bound
  intro s hs
  apply (monomial_error _ _ hx hy d hd close _).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc s hs) hd

def denominator (p : Terms n) : ℤ := (3*weight p+1)*(heightCap p+1)

theorem denominator_pos (p : Terms n) : 0 < denominator p :=
  mul_pos (by have := weight_nonneg p; omega) (by have := cap_nonneg p; omega)

/-- An integer grid point witnessing a negative cubic on the unit box. Its
coordinates are bounded by the displayed function of the input before any
search; the grid is not supplied to the decision verifier. -/
theorem negative_grid (p : Terms n) (hc : ∀ s∈p,degree s.2≤3)
    (neg : ∃ x∈box n,eval p x < 0) :
    ∃ z : Fin n → ℤ,(∀ i,0≤z i ∧ z i≤denominator p) ∧
      eval p (fun i => (z i:ℝ)/(denominator p:ℝ)) < 0 := by
  obtain ⟨x,hx,low⟩ := neg
  obtain ⟨a,ha,ma,_⟩ := approximation p
  have lt := (ma hx).trans_lt low
  have gap := minimum_gap p hc a ha ma lt.ne
  rw [abs_of_neg lt] at gap
  let K := denominator p
  have pos : (0:ℝ) < K := by exact_mod_cast denominator_pos p
  let z := fun i => ⌊(K:ℝ)*a i⌋
  let y := fun i => (z i:ℝ)/(K:ℝ)
  have lower (i : Fin n) : 0≤z i := Int.floor_nonneg.mpr (mul_nonneg pos.le (ha.1 i))
  have upper (i : Fin n) : (z i:ℝ) ≤ (K:ℝ)*a i := Int.floor_le _
  have top (i : Fin n) : (K:ℝ)*a i ≤ (K:ℝ) := by simpa using mul_le_mul_of_nonneg_left (ha.2 i) pos.le
  have ylo (i : Fin n) : 0≤y i := div_nonneg (by exact_mod_cast lower i) pos.le
  have yhi (i : Fin n) : y i≤a i := (div_le_iff₀ pos).mpr (by simpa [mul_comm] using upper i)
  have hy : y∈box n := ⟨ylo,fun i => (yhi i).trans (ha.2 i)⟩
  refine ⟨z,fun i => ⟨lower i,by exact_mod_cast (upper i).trans (top i)⟩,?_⟩
  have close (i : Fin n) : |a i-y i|≤1/(K:ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (yhi i)),le_div_iff₀ pos,sub_mul]
    have fl := Int.lt_floor_add_one ((K:ℝ)*a i)
    change _-(z i:ℝ)/K*K≤1
    rw [div_mul_cancel₀ _ pos.ne']; change (K:ℝ)*a i < (z i:ℝ)+1 at fl
    linarith only [fl,mul_comm (K:ℝ) (a i)]
  have err := error_bound p hc a y ha hy _ (by positivity) close
  have d : (0:ℝ) < (heightCap p:ℝ)+1 := by
    have h : (0:ℝ)≤heightCap p := by exact_mod_cast cap_nonneg p
    linarith
  have eq : (K:ℝ)=(3*(weight p:ℝ)+1)*((heightCap p:ℝ)+1) := by simp [K,denominator]
  have strict : (weight p:ℝ)*(3*(1/(K:ℝ))) < 1/((heightCap p:ℝ)+1) := by
    rw [show (weight p:ℝ)*(3*(1/(K:ℝ)))=(3*(weight p:ℝ))/K by ring,div_lt_div_iff₀ pos d,eq]
    nlinarith only [d]
  change eval p y < 0
  linarith [(abs_le.mp err).1]

theorem scale_homogeneous (p : Terms n) (d : ℕ) (hd : ∀ s∈p,degree s.2=d) (x : V n) (k : ℝ) :
    eval p (fun i => k*x i)=k^d*eval p x := by
  induction p with
  | nil => simp [eval]
  | cons s p ih =>
    have poweq : power s.2 (fun i => k*x i)=k^d*power s.2 x := by
      simp only [power,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]; rw [show (∑ i,s.2 i)=d from hd s (by simp)]
    change (s.1:ℝ)*power s.2 _+eval p _=k^d*((s.1:ℝ)*power s.2 x+eval p x)
    rw [poweq,ih (fun t ht => hd t (List.mem_cons_of_mem _ ht))]; ring

theorem negative_direction (p : Terms n) (hc : ∀ s∈p,degree s.2=3)
    (neg : ∃ x∈box n,eval p x < 0) :
    ∃ z : Fin n → ℤ,(∀ i,0≤z i ∧ z i≤denominator p) ∧ eval p (fun i => (z i:ℝ)) < 0 := by
  obtain ⟨z,hz,low⟩ := negative_grid p (fun s hs => (hc s hs).le) neg
  refine ⟨z,hz,?_⟩
  have pos : (0:ℝ)<denominator p := by exact_mod_cast denominator_pos p
  have eql := scale_homogeneous p 3 hc (fun i => (z i:ℝ)/denominator p) (denominator p)
  simp only [mul_div_cancel₀ _ pos.ne'] at eql
  rw [eql]; exact mul_neg_of_pos_of_neg (pow_pos pos _) low

/-- A single linear width in the coefficient bits works simultaneously in
all chart dimensions up to four. The constant is deliberately coarse. -/
def rankFourWidth (S : ℕ) := (20^4+1)*(20^4+S+8)

theorem denominator_bits (p : Terms n) (hn : n≤4) (S : ℕ) (size : weight p≤(2:ℤ)^S) :
    denominator p≤(2:ℤ)^rankFourWidth S := by
  let D := Fintype.card (Id n)
  have dim : D≤20^4 := by
    apply (Fintype.card_subtype_le _).trans
    simp only [Fintype.card_pi,Fintype.card_fin,Finset.prod_const,Finset.card_univ]
    change (bound n+1)^n≤20^4
    apply (Nat.pow_le_pow_left (show bound n+1≤20 by unfold bound; omega) n).trans
    exact Nat.pow_le_pow_right (by decide) hn
  have fac : (D.factorial:ℤ) ≤ (2:ℤ)^(D*D) := by
    have d : D≤2^D := Nat.lt_two_pow_self.le
    exact_mod_cast D.factorial_le_pow.trans ((Nat.pow_le_pow_left d D).trans_eq (pow_mul 2 D D).symm)
  have one : 1≤(2:ℤ)^S := one_le_pow₀ (by decide)
  have hw := weight_nonneg p
  have h : 2+6*weight p≤(2:ℤ)^(S+3) := by rw [pow_add]; norm_num; linarith
  have a : (3:ℤ)^D≤(2:ℤ)^(2*D) := by rw [pow_mul]; exact pow_le_pow_left₀ (by decide) (by decide) _
  have b : (2+6*weight p)^D≤(2:ℤ)^((S+3)*D) := by rw [pow_mul]; exact pow_le_pow_left₀ (by omega) h _
  let E := D*D+2*D+(S+3)*D
  have cap : heightCap p≤(2:ℤ)^E := by
    unfold heightCap CubicPencilHeight.cap
    apply (mul_le_mul (mul_le_mul fac a (by positivity) (by positivity)) b (pow_nonneg (by omega) _) (by positivity)).trans_eq
    dsimp [E]; rw [pow_add,pow_add]
  have big : 1≤(2:ℤ)^E := one_le_pow₀ (by decide)
  have cap1 : heightCap p+1≤(2:ℤ)^(E+1) := by rw [pow_succ]; omega
  have w1 : 3*weight p+1≤(2:ℤ)^(S+2) := by rw [pow_add]; norm_num; omega
  apply (mul_le_mul w1 cap1 (by have := cap_nonneg p; omega) (by positivity)).trans
  rw [←pow_add]; apply pow_le_pow_right₀ (by decide)
  dsimp [E,rankFourWidth]
  have sq := Nat.mul_self_le_mul_self dim
  have sd := Nat.mul_le_mul_left S dim
  nlinarith only [sq,sd,dim]

end CubicBoxHeight
