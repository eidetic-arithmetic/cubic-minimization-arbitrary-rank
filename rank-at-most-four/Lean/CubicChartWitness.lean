import CubicBoxHeight

namespace CubicChartWitness
open CubicDeformedBox CubicMomentRows CubicBoxHeight
open scoped BigOperators
variable {n : ℕ}

private def faceExp (i : Fin n) (e : Exponent n) := Function.update e i 0
def face (p : Terms n) (i : Fin n) : Terms n := p.map (fun t => (t.1,faceExp i t.2))
theorem face_weight (p : Terms n) (i : Fin n) : weight (face p i)=weight p := by simp [weight,face,List.map_map,Function.comp_def]
theorem face_degree (p : Terms n) (i : Fin n) (hc : ∀ s∈p,degree s.2≤3) : ∀ t∈face p i,degree t.2≤3 := by
  intro t ht; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  apply (Finset.sum_le_sum (f:=faceExp i s.2) (g:=s.2) (s:=Finset.univ) _).trans (hc s hs)
  intro j _; by_cases eq : j=i <;> simp [faceExp,Function.update,eq]

theorem face_eval (p : Terms n) (i : Fin n) (x : V n) : eval (face p i) x=eval p (Function.update x i 1) := by
  have mon (e : Exponent n) : power (faceExp i e) x=power e (Function.update x i 1) := by
    apply Finset.prod_congr rfl; intro j _; by_cases eq : j=i <;> simp [faceExp,Function.update,eq]
  simp [eval,face,List.map_map,Function.comp_def,mon]

def Shell (x : V n) : Prop := x∈box n ∧ ∃ i,x i=1
theorem shell_lower (p : Terms n) (hc : ∀ s∈p,degree s.2≤3) (pos : ∀ x,Shell x → 0 < eval p x)
    (x : V n) (xs : Shell x) : 1/((heightCap p:ℝ)+1) < eval p x := by
  obtain ⟨hx,i,bi⟩ := xs
  have hp (v : V n) (hv : v∈box n) : 0 < eval (face p i) v := by
    rw [face_eval]; apply pos
    refine ⟨⟨?_,?_⟩,i,Function.update_self ..⟩ <;> intro j <;> by_cases eq : j=i
    · subst j; simp
    · simpa [Function.update_of_ne eq] using hv.1 j
    · subst j; simp
    · simpa [Function.update_of_ne eq] using hv.2 j
  obtain ⟨a,ha,ma,_⟩ := approximation (face p i)
  have gap := minimum_gap _ (face_degree p i hc) _ ha ma (hp a ha).ne'
  rw [abs_of_pos (hp a ha)] at gap
  have eq : Function.update x i 1=x := by rw [←bi,Function.update_eq_self]
  have H : heightCap (face p i)=heightCap p := by simp [heightCap,face_weight]
  simpa [H,face_eval,eq] using gap.trans_le (ma hx)

def intEval (p : Terms n) (z : Fin n → ℤ) :=
  (p.map (fun t => t.1*∏ i,(z i)^t.2 i)).sum
theorem eval_integer (p : Terms n) (z : Fin n → ℤ) : eval p (fun i => (z i:ℝ))=(intEval p z:ℝ) := by
  simp [eval,intEval,power,Int.cast_list_sum,List.map_map,Function.comp_def]
theorem small_terms (q : Terms n) (hq : ∀ s∈q,degree s.2≤2) (x : V n) (R : ℝ) (one : 1≤R)
    (hx : ∀ i,|x i|≤R) : |eval q x|≤(weight q:ℝ)*R^2 := by
  change |score q (fun e => power e x)|≤_
  apply score_bound; intro s hs
  change |∏ i,x i^s.2 i|≤_
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i,R^(s.2 i) := by
      apply Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => ?_)
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx j) _
    _ = R^(degree s.2) := Finset.prod_pow_eq_pow_sum ..
    _ ≤ _ := pow_le_pow_right₀ one (hq _ hs)

theorem positive_sublevel (p q : Terms n) (hc : ∀ s∈p,degree s.2=3) (hq : ∀ s∈q,degree s.2≤2)
    (pos : ∀ x,Shell x → 0 < eval p x) (z : Fin n → ℤ) (nn : ∀ i,0≤z i)
    (low : eval p (fun i => (z i:ℝ))+eval q (fun i => (z i:ℝ))≤0) :
    ∀ i,z i≤weight q*(heightCap p+1) := by
  intro j
  obtain ⟨i,_,mx⟩ := Finset.exists_max_image Finset.univ z ⟨j,Finset.mem_univ _⟩
  have H := cap_nonneg p
  have Q := weight_nonneg q
  by_cases zero : z i=0
  · apply (mx j (Finset.mem_univ _)).trans; rw [zero]; positivity
  have zi := nn i
  have one : (1:ℝ)≤z i := by exact_mod_cast (show (1:ℤ)≤z i by omega)
  have Z : (0:ℝ)<z i := by linarith
  let y : V n := fun k => (z k:ℝ)/(z i:ℝ)
  have shell : Shell y := by
    refine ⟨⟨fun k => div_nonneg (by exact_mod_cast nn k) Z.le,fun k => ?_⟩,i,div_self Z.ne'⟩
    exact (div_le_one Z).mpr (by exact_mod_cast mx k (Finset.mem_univ _))
  have cut := shell_lower p (fun s hs => (hc s hs).le) pos y shell
  have eq := scale_homogeneous p 3 hc y (z i)
  simp only [y,mul_div_cancel₀ _ Z.ne'] at eq
  have err := small_terms q hq (fun k => (z k:ℝ)) (z i) one (fun k => by change |(z k:ℝ)| ≤ (z i:ℝ); rw [abs_of_nonneg (by exact_mod_cast nn k)]; exact_mod_cast mx k (Finset.mem_univ _))
  rw [eq] at low
  have small : (z i:ℝ)*eval p y ≤ (weight q:ℝ) := by
    apply le_of_not_gt; intro bad
    have := mul_lt_mul_of_pos_right bad (sq_pos_of_pos Z)
    nlinarith only [this,low,(abs_le.mp err).1]
  have D : (0:ℝ)<(heightCap p:ℝ)+1 := by exact_mod_cast (show (0:ℤ)<heightCap p+1 by omega)
  have u := (mul_lt_mul_of_pos_left cut Z).trans_le small
  have ub : (z i:ℝ) < (weight q:ℝ)*((heightCap p:ℝ)+1) := by
    apply (div_lt_iff₀ D).mp; simpa [div_eq_mul_inv] using u
  exact (mx j (Finset.mem_univ _)).trans (by exact_mod_cast ub.le)

/-- One integer scaling of the certified negative direction dominates
every quadratic and lower term, including the input threshold. -/
theorem negative_sublevel (p q : Terms n) (hc : ∀ s∈p,degree s.2=3) (hq : ∀ s∈q,degree s.2≤2)
    (neg : ∃ x∈box n,eval p x < 0) :
    ∃ z : Fin n → ℤ,(∀ i,0≤z i ∧ z i≤(weight q*(denominator p)^2+1)*denominator p) ∧
      eval p (fun i => (z i:ℝ))+eval q (fun i => (z i:ℝ))≤0 := by
  obtain ⟨v,hv,low⟩ := negative_direction p hc neg
  let K := denominator p
  let k := weight q*K^2+1
  have ki : 1≤K := denominator_pos p
  have qw := weight_nonneg q
  have ik : 1≤k := by dsimp [k]; nlinarith only [mul_nonneg qw (sq_nonneg K)]
  have kr : (1:ℝ)≤k := by exact_mod_cast ik
  have dr : (1:ℝ)≤K := by exact_mod_cast ki
  have kpos : (0:ℝ)<k := by linarith
  let z := fun i => k*v i
  have nz (i) : 0≤z i := mul_nonneg (by omega) (hv i).1
  have ub (i) : z i≤k*K := mul_le_mul_of_nonneg_left (hv i).2 (by omega)
  refine ⟨z,fun i => ⟨nz i,ub i⟩,?_⟩
  have lead := scale_homogeneous p 3 hc (fun i => (v i:ℝ)) (k:ℝ)
  have ev : eval p (fun i => (z i:ℝ))=(k:ℝ)^3*eval p (fun i => (v i:ℝ)) := by simpa [z] using lead
  have one : (1:ℝ)≤(k:ℝ)*(K:ℝ) := one_le_mul_of_one_le_of_one_le kr dr
  have err := small_terms q hq (fun i => (z i:ℝ)) _ one (fun i => by
    change |(z i:ℝ)| ≤ (k:ℝ)*(K:ℝ); rw [abs_of_nonneg (by exact_mod_cast nz i)]; exact_mod_cast ub i)
  have integ : intEval p v < 0 := by rw [eval_integer] at low; exact_mod_cast low
  have drop : eval p (fun i => (v i:ℝ)) ≤ -1 := by rw [eval_integer]; exact_mod_cast (show intEval p v≤ -1 by omega)
  have loss := mul_le_mul_of_nonneg_left drop (pow_pos kpos 3).le
  have defk : (k:ℝ)=(weight q:ℝ)*(K:ℝ)^2+1 := by simp [k]
  rw [ev]
  nlinarith only [loss,(abs_le.mp err).2,congrArg (fun t : ℝ => (k:ℝ)^2*t) defk,sq_nonneg (k:ℝ)]

def chartWidth (S : ℕ) := S+3*rankFourWidth S+2

theorem regular_witness (p q : Terms n) (hc : ∀ s∈p,degree s.2=3) (hq : ∀ s∈q,degree s.2≤2)
    (hn : n≤4) (S : ℕ) (hs : weight p≤(2:ℤ)^S) (hq' : weight q≤(2:ℤ)^S)
    (sign : (∃ x∈box n,eval p x < 0) ∨ (∀ x,Shell x → 0 < eval p x))
    (yes : ∃ z : Fin n → ℤ,(∀ i,0≤z i) ∧ eval p (fun i => (z i:ℝ))+eval q (fun i => (z i:ℝ))≤0) :
    ∃ z : Fin n → ℤ,(∀ i,0≤z i ∧ z i≤(2:ℤ)^chartWidth S) ∧
      eval p (fun i => (z i:ℝ))+eval q (fun i => (z i:ℝ))≤0 := by
  let B := rankFourWidth S
  let K := denominator p
  have small : K≤(2:ℤ)^B := denominator_bits p hn S hs
  have kp : 1≤K := denominator_pos p
  have qpos := weight_nonneg q
  have on : 1≤(2:ℤ)^B := one_le_pow₀ (by decide)
  have cut : (weight q*K^2+1)*K≤(2:ℤ)^chartWidth S := by
    have pr := mul_le_mul hq' (pow_le_pow_left₀ (by omega : (0:ℤ)≤K) small 2) (sq_nonneg _) (by positivity)
    have a : 1≤(2:ℤ)^S*((2:ℤ)^B)^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by decide)) (one_le_pow₀ on)
    have b := mul_le_mul (show weight q*K^2+1≤2*((2:ℤ)^S*((2:ℤ)^B)^2) by omega) small (by omega) (by positivity)
    apply b.trans
    rw [show chartWidth S=S+(B*2+B)+2 by dsimp [chartWidth,B]; omega,pow_add,pow_add,pow_add,pow_mul]; norm_num
    nlinarith only [show (0:ℤ)≤(2:ℤ)^S*((2:ℤ)^B)^2*(2:ℤ)^B by positivity]
  rcases sign with neg|pos
  · obtain ⟨z,b,good⟩ := negative_sublevel p q hc hq neg
    exact ⟨z,fun i => ⟨(b i).1,(b i).2.trans cut⟩,good⟩
  · obtain ⟨z,nn,good⟩ := yes
    have ub := positive_sublevel p q hc hq pos z nn good
    have cap := cap_nonneg p
    have wt := weight_nonneg p
    have hv : heightCap p+1≤K := by dsimp [K,denominator]; nlinarith only [mul_nonneg wt (by omega : 0≤heightCap p+1)]
    have m : weight q≤weight q*K^2 := by simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ kp (n:=2)) qpos
    have b : weight q*(heightCap p+1)≤(weight q*K^2+1)*K := mul_le_mul (by omega : weight q≤weight q*K^2+1) hv (by omega : 0≤heightCap p+1) (by omega : 0≤weight q*K^2+1)
    exact ⟨z,fun i => ⟨nn i,(ub i).trans (b.trans cut)⟩,good⟩

end CubicChartWitness
