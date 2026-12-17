import TernaryUnitDescent
import IntegralUnitPeriod
import CubicNorm
import NormFaceOrbitChecks

/-! Exact minimization of the power-basis norm in Q(cuberoot 2) on every
rationally translated nonnegative orthant. Scalar denominators select an
arbitrary residue class, and the algorithm returns original coordinates. -/
namespace TranslatedCubicNorm
open CubicPolyhedra CubicOrthantReduction IntegerLineOptimizer TernarySlices
open TernaryLeading TernaryCoerciveCells TernaryUnitDescent IntegralUnitPeriod Matrix

def fac (D : ℕ) (c : Point 3) (i : Fin 3) : List (Factor 3) := [(c i,none),(D,some i)]
def poly (D : ℕ) (c : Point 3) : Objective 3 :=
  let a := fac D c 0
  let b := fac D c 1
  let d := fac D c 2
  expand3 1 a a a ++ expand3 2 b b b ++ expand3 4 d d d ++ expand3 (-6) a b d

def pointNorm (z : Point 3) : ℤ := CubicNorm.norm 2 (z 0) (z 1) (z 2)
def representative (D : ℕ) (c x : Point 3) : Point 3 := fun i => (D:ℤ)*x i+c i

theorem poly_eval (D : ℕ) (c x : Point 3) :
    evaluate (poly D c) x=(pointNorm (representative D c x):ℚ) := by
  simp [poly,eval_append,expand3_eval,fac,factorValue,pointNorm,representative,CubicNorm.norm]; ring

def H (x : Fin 3 → ℝ) : ℝ := (x 0)^3+2*(x 1)^3+4*(x 2)^3-6*x 0*x 1*x 2

theorem poly_leading (D : ℕ) (c : Point 3) (x : Fin 3 → ℝ) :
    form (poly D c) x=(D:ℝ)^3*H x := by
  simp [poly,leading_append,leading_expand,linSum,linFac,fac,H]; ring

def backwards : Mat 3 := !![-1,0,2; 1,-1,0; 0,1,-1]
def forwards : Mat 3 := !![1,2,2; 1,1,2; 1,1,1]
def unit : (Mat 3)ˣ := ⟨backwards,forwards,by decide,by decide⟩

theorem norm_back (z : Point 3) : pointNorm (backwards.mulVec z)=pointNorm z := by
  have h := CubicNorm.norm_mul 2 (z 0) (z 1) (z 2) (-1) 1 0
  rw [CubicNorm.norm_inverse_unit,mul_one] at h
  convert h using 1 <;> simp [pointNorm,backwards,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem norm_power (m : ℕ) (z : Point 3) : pointNorm ((backwards^m).mulVec z)=pointNorm z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih => rw [pow_succ,← Matrix.mulVec_mulVec,ih,norm_back]

noncomputable def theta : ℝ := (2:ℝ)^((3:ℝ)⁻¹)

theorem theta_cube : theta^3=2 := Real.rpow_inv_natCast_pow (n:=3) (by norm_num : 0 ≤ (2:ℝ)) (by decide)
theorem theta_bounds : 1<theta ∧ theta<2 := by
  have hp : 0<theta := Real.rpow_pos_of_pos (by norm_num) _
  have ht := theta_cube
  constructor
  · by_contra! h
    have hs := pow_le_pow_left₀ hp.le h 3
    norm_num at hs; linarith
  · by_contra! h
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h 3
    norm_num at hs; linarith

theorem norm_axis (x : Fin 3 → ℝ) (hx : ∀ i,0 ≤ x i) (hn : x≠0) (hz : H x ≤ 0) :
    0<x 2 ∧ x 0=theta^2*x 2 ∧ x 1=theta*x 2 := by
  let t := theta
  have ht : t^3=2 := theta_cube
  have hp : 0<t := zero_lt_one.trans theta_bounds.1
  have ex : H x=(x 0)^3+(t*x 1)^3+(t^2*x 2)^3-3*(x 0)*(t*x 1)*(t^2*x 2) := by
    unfold H; linear_combination -(x 1^3+(t^3+2)*x 2^3-3*x 0*x 1*x 2)*ht
  have h₁ := mul_nonneg hp.le (hx 1)
  have h₂ := mul_nonneg (sq_nonneg t) (hx 2)
  have sumpos : 0<x 0+t*x 1+t^2*x 2 := by
    by_contra! hb
    have he₀ : x 0=0 := by linarith [hx 0]
    have he₁ : x 1=0 := (mul_eq_zero.mp (le_antisymm (by linarith [hx 0]) h₁)).resolve_left hp.ne'
    have he₂ : x 2=0 := (mul_eq_zero.mp (le_antisymm (by linarith [hx 0]) h₂)).resolve_left (pow_ne_zero _ hp.ne')
    apply hn; funext i; fin_cases i <;> assumption
  have hid := NormFaceOrbitChecks.cubeDifference (x 0) (t*x 1) (t^2*x 2)
  rw [← ex] at hid
  have hs : (x 0-t*x 1)^2+(t*x 1-t^2*x 2)^2+(t^2*x 2-x 0)^2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ sumpos
    linarith only [hid,hz]
  have e₀ : x 0=t*x 1 := by nlinarith [sq_nonneg (t*x 1-t^2*x 2),sq_nonneg (t^2*x 2-x 0)]
  have e₁ : t*x 1=t^2*x 2 := by nlinarith [sq_nonneg (x 0-t*x 1),sq_nonneg (t^2*x 2-x 0)]
  have e : x 1=t*x 2 := by apply mul_left_cancel₀ hp.ne'; nlinarith only [e₁]
  refine ⟨lt_of_le_of_ne (hx 2) (fun hzero => ?_),e₀.trans e₁,e⟩
  have h₂' := hzero.symm
  have h₁' : x 1=0 := by simp [e,h₂']
  have h₀' : x 0=0 := by simp [e₀,h₁']
  apply hn; funext i; fin_cases i <;> assumption

noncomputable def toReal : Mat 3 →+* Matrix (Fin 3) (Fin 3) ℝ := (Int.castRingHom ℝ).mapMatrix

theorem realImage_eq (M : Mat 3) (x : Fin 3 → ℝ) : realImage M x=(toReal M).mulVec x := rfl

theorem power_eigen (M : Mat 3) (x : Fin 3 → ℝ) (k : ℝ) (he : realImage M x=k • x) (m : ℕ) :
    realImage (M^m) x=k^m • x := by
  rw [realImage_eq,map_pow]
  rw [realImage_eq] at he
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul,ih,smul_smul,pow_succ,mul_comm]

theorem contracts_power (D : ℕ) (hD : 0<D) (c : Point 3) (m : ℕ) (hm : 0 < m) :
    contracts (poly D c) (backwards^m) := by
  intro x hx hn hg
  have hpos : 0<(D:ℝ)^3 := pow_pos (by exact_mod_cast hD) _
  rw [poly_leading] at hg
  obtain ⟨hz,h₀,h₁⟩ := norm_axis x hx hn (nonpos_of_mul_nonpos_right hg hpos)
  have hp : 0<theta := zero_lt_one.trans theta_bounds.1
  have allpos (i : Fin 3) : 0<x i := by
    fin_cases i
    · change 0<x 0; rw [h₀]; positivity
    · change 0<x 1; rw [h₁]; positivity
    · exact hz
  have he : realImage backwards x=(theta-1) • x := by
    funext i
    fin_cases i <;> simp [realImage,backwards,Fin.sum_univ_three,h₀,h₁] <;>
      ring_nf <;> rw [theta_cube] <;> ring
  have hpow := power_eigen _ _ _ he m
  have hk : 0<theta-1 := sub_pos.mpr theta_bounds.1
  have hc : theta-1<1 := by linarith [theta_bounds.2]
  rw [hpow]
  refine ⟨fun i => mul_pos (pow_pos hk m) (allpos i),?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact mul_lt_of_lt_one_left (Finset.sum_pos (fun i _ => allpos i) Finset.univ_nonempty)
    (pow_lt_one₀ hk.le hc (Nat.ne_of_gt hm))

def shellSolve (D : ℕ) (hD : 0<D) (c : Point 3) : Answer (Point 3) :=
  let m := period unit D hD c
  let M := backwards^m
  TernaryUnitDescent.solve (poly D c) M (offset M c D) (contracts_power D hD c m (period_spec unit D hD c).1)

theorem shellSolve_correct (D : ℕ) (hD : 0<D) (c : Point 3) :
    Correct (evaluate (poly D c)) nonneg (shellSolve D hD c) := by
  let m := period unit D hD c
  let M := backwards^m
  apply TernaryUnitDescent.solve_correct (poly D c) M (offset M c D) (contracts_power D hD c m (period_spec unit D hD c).1)
  intro x _
  have hh := affine_coset M c x D (period_spec unit D hD c).2
  change representative D c (image M (offset M c D) x)=M.mulVec (representative D c x) at hh
  rw [poly_eval,poly_eval,hh,norm_power]

theorem theta_irrational : Irrational theta := by
  apply irrational_nrt_of_notint_nrt 3 2 (by simpa using theta_cube) _ (by decide)
  rintro ⟨z,hz⟩
  have h := theta_bounds
  rw [hz] at h
  have ha : (1:ℤ)<z := by exact_mod_cast h.1
  have hb : z<(2:ℤ) := by exact_mod_cast h.2
  omega

theorem norm_positive {x : Point 3} (hx : nonneg x) (hn : x≠0) : 0<pointNorm x := by
  apply lt_of_not_ge
  intro hneg
  let u : Fin 3 → ℝ := fun i => x i
  have hu : u≠0 := by
    intro he; apply hn; funext i
    have hz := congrFun he i
    change (x i:ℝ)=0 at hz
    exact_mod_cast hz
  have he : H u=(pointNorm x:ℝ) := by simp [u,H,pointNorm,CubicNorm.norm]
  obtain ⟨hp,_,hr⟩ := norm_axis u (fun i => by dsimp [u]; exact_mod_cast hx i) hu
    (by rw [he]; exact_mod_cast hneg)
  have hd : (x 2:ℝ)≠0 := ne_of_gt hp
  apply theta_irrational
  refine ⟨(x 1:ℚ)/(x 2:ℚ),?_⟩
  push_cast; exact (div_eq_iff hd).2 hr

theorem forward_inverse (x : Point 3) : backwards.mulVec (forwards.mulVec x)=x := by
  rw [Matrix.mulVec_mulVec,show backwards*forwards=1 from unit.val_inv,Matrix.one_mulVec]

def unitPoint : ℕ → Point 3
  | 0 => ![1,1,1]
  | k+1 => forwards.mulVec (unitPoint k)

theorem unitPoint_spec (k : ℕ) : pointNorm (unitPoint k)=1 ∧ ∀ i,(k:ℤ)+1 ≤ unitPoint k i := by
  induction k with
  | zero => exact ⟨by decide,by decide⟩
  | succ k ih =>
    change pointNorm (forwards.mulVec (unitPoint k))=1 ∧ _
    rw [← norm_back,forward_inverse,ih.1]
    refine ⟨rfl,fun i => ?_⟩
    have h₀ := ih.2 0; have h₁ := ih.2 1; have h₂ := ih.2 2
    fin_cases i <;> simp [unitPoint,forwards,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> omega

def unitWitness (c : Point 3) : Point 3 := unitPoint (TernaryCoercive.top c).toNat-c

theorem unitWitness_correct (c : Point 3) (hc : nonneg c) (hz : c≠0) :
    Correct (evaluate (poly 1 c)) nonneg (.minimum (unitWitness c)) := by
  let k := (TernaryCoercive.top c).toNat
  have hu := unitPoint_spec k
  have hfeas : nonneg (unitWitness c) := by
    intro i
    have ht := (TernaryCoercive.top_spec c).1 i
    have hm := hu.2 i
    change 0 ≤ unitPoint k i-c i
    dsimp [k] at hm ⊢; omega
  refine ⟨hfeas,fun x hx => ?_⟩
  have he : representative 1 c (unitWitness c)=unitPoint k := by ext i; simp [representative,unitWitness,k]
  have hp : nonneg (representative 1 c x) := fun i => by simpa [representative] using add_nonneg (hx i) (hc i)
  have hn : representative 1 c x≠0 := by
    intro h; apply hz; funext i
    have hh := congrFun h i
    simp [representative] at hh
    change c i=0
    have := hx i; have := hc i; omega
  rw [poly_eval,poly_eval,he,hu.1]
  exact_mod_cast (show (1:ℤ) ≤ pointNorm (representative 1 c x) from norm_positive hp hn)

theorem origin_unit (D : ℕ) (c : Point 3) (hc : nonneg c) (hu : pointNorm c=1) :
    Correct (evaluate (poly D c)) nonneg (.minimum 0) := by
  refine ⟨fun _ => le_rfl,fun x hx => ?_⟩
  have hvec : representative D c 0=c := by ext i; simp [representative]
  have hp : nonneg (representative D c x) := fun i => add_nonneg (mul_nonneg (Int.natCast_nonneg _) (hx i)) (hc i)
  have hn : representative D c x≠0 := by
    intro he
    have hz : c=0 := by
      funext i; have hi := congrFun he i
      change (D:ℤ)*x i+c i=0 at hi
      change c i=0
      have := mul_nonneg (Int.natCast_nonneg D) (hx i); have := hc i; omega
    simp [hz,pointNorm,CubicNorm.norm] at hu
  rw [poly_eval,poly_eval,hvec,hu]
  exact_mod_cast (show (1:ℤ) ≤ pointNorm (representative D c x) from norm_positive hp hn)

def solve (D : ℕ) (hD : 0<D) (c : Point 3) : Answer (Point 3) :=
  if D=1 ∧ (∀ i,0 ≤ c i) ∧ c≠0 then .minimum (unitWitness c)
  else if c=0 then .minimum 0 else if (∀ i,0 ≤ c i) ∧ pointNorm c=1 then .minimum 0 else shellSolve D hD c

theorem solve_correct (D : ℕ) (hD : 0<D) (c : Point 3) :
    Correct (evaluate (poly D c)) nonneg (solve D hD c) := by
  unfold solve
  split <;> rename_i h
  · obtain ⟨rfl,hc,hz⟩ := h
    exact unitWitness_correct c hc hz
  split
  · rename_i hc; subst c
    refine ⟨fun _ => le_rfl,fun x hx => ?_⟩
    have hp : nonneg (representative D 0 x) := fun i => by
      simpa [representative] using mul_nonneg (Int.natCast_nonneg D) (hx i)
    have h₀ : pointNorm (representative D 0 (0:Point 3))=0 := by simp [representative,pointNorm,CubicNorm.norm]
    rw [poly_eval,poly_eval,h₀]
    by_cases he : representative D 0 x=0
    · simp [he,pointNorm,CubicNorm.norm]
    · exact_mod_cast (norm_positive hp he).le
  · split
    · rename_i hu; exact origin_unit _ _ hu.1 hu.2
    · exact shellSolve_correct _ hD _

noncomputable def realValue (z : Point 3) : ℝ := (z 0:ℝ)+theta*z 1+theta^2*z 2

theorem norm_of_real_nonneg (z : Point 3) (h : 0 ≤ realValue z) : 0 ≤ pointNorm z := by
  let X : ℝ := z 0
  let Y : ℝ := theta*z 1
  let Z : ℝ := theta^2*z 2
  have he : (pointNorm z:ℝ)=X^3+Y^3+Z^3-3*X*Y*Z := by
    simp [X,Y,Z,pointNorm,CubicNorm.norm]
    linear_combination -((z 1:ℝ)^3+(theta^3+2)*(z 2:ℝ)^3-3*(z 0:ℝ)*z 1*z 2)*theta_cube
  change 0 ≤ X+Y+Z at h
  have hid := NormFaceOrbitChecks.cubeDifference X Y Z
  rw [← he] at hid
  have hp := mul_nonneg h (add_nonneg (add_nonneg (sq_nonneg (X-Y)) (sq_nonneg (Y-Z))) (sq_nonneg (Z-X)))
  have hreal : (0:ℝ) ≤ (pointNorm z:ℝ) := by linarith only [hp,hid]
  exact_mod_cast hreal

theorem real_bound (z : Point 3) (hz : nonneg z) : (TernaryCoercive.top z:ℝ) ≤ realValue z := by
  have hp := theta_bounds.1.le
  have hp₂ : 1 ≤ theta^2 := by nlinarith [sq_nonneg (theta-1)]
  have h (i) : (0:ℝ) ≤ z i := by exact_mod_cast hz i
  have h₁ := mul_le_mul_of_nonneg_right hp (h 1)
  have h₂ := mul_le_mul_of_nonneg_right hp₂ (h 2)
  obtain ⟨i,hi⟩ := (TernaryCoercive.top_spec z).2
  rw [← hi]; unfold realValue
  fin_cases i <;> dsimp <;> linarith [h 0,h 1,h 2]

theorem returns_minimum (D : ℕ) (hd : 0<D) (c : Point 3) :
    ∃ x,solve D hd c=.minimum x ∧ nonneg x ∧
      ∀ y,nonneg y → evaluate (poly D c) x ≤ evaluate (poly D c) y := by
  have corr := solve_correct D hd c
  cases hs : solve D hd c with
  | minimum x => rw [hs] at corr; exact ⟨x,rfl,corr⟩
  | empty => rw [hs] at corr; exact False.elim (corr 0 (fun _ => le_rfl))
  | unbounded =>
    rw [hs] at corr
    obtain ⟨K,hK⟩ := exists_nat_gt (-realValue c)
    let f := poly D c
    let m := evaluate f (TernaryCoercive.boxMinimum f K)
    obtain ⟨x,hx,hbad⟩ := corr (min m 0)
    by_cases hl : (TernaryCoercive.top x) ≤ K
    · have hh := (TernaryCoercive.box_spec f K).2 x ⟨hx,fun i => ((TernaryCoercive.top_spec x).1 i).trans hl⟩
      exact False.elim ((not_lt_of_ge hh) (hbad.trans_le (min_le_left ..)))
    · have hh := real_bound x hx
      have hR : (K:ℝ)<TernaryCoercive.top x := by exact_mod_cast lt_of_not_ge hl
      have h₁ : (1:ℝ) ≤ D := by exact_mod_cast hd
      have hpos : 0 ≤ realValue x := by linarith [Nat.cast_nonneg (α:=ℝ) K]
      have hv : realValue (representative D c x)=(D:ℝ)*realValue x+realValue c := by
        simp [realValue,representative]; ring
      have hnorm := norm_of_real_nonneg (representative D c x) (by rw [hv]; nlinarith [mul_le_mul_of_nonneg_right h₁ hpos])
      have neg := hbad.trans_le (min_le_right ..)
      rw [poly_eval] at neg
      exact False.elim ((not_lt_of_ge (show (0:ℚ) ≤ pointNorm (representative D c x) by exact_mod_cast hnorm)) neg)

end TranslatedCubicNorm
