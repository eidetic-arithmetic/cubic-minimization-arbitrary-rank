import CubicScalarDifference

/-! Translating along a rational nonzero direction identifies conjugate linear
factors via the three roots of a single cubic polynomial. -/
namespace CubicHyperplaneConjugacy
open CubicPolyhedra CubicSingularJoins CubicGeometricRadical
variable {n : ℕ} {K : Type*} [Field K] [CharZero K]
abbrev V := Vec n K

/-- Two distinct linear factors can be detected by their roots along parallel
lines. The third linear factor is given by the sum of the three roots. -/
theorem two_roots (f : Objective n) (e : Vec n K) (L M : Vec n K →ₗ[K] K)
    (different : L≠M)
    (rootL : ∀ x,cubic f castQ (x+(-(L x)) • e)=0)
    (rootM : ∀ x,cubic f castQ (x+(-(M x)) • e)=0) :
    ∀ x,cubic f castQ x=L x*M x*(polar f castQ e x-(L x+M x)*cubic f castQ e) := by
  let B := directionForm f e
  let A := cubic f castQ e
  let R := B-A • (L+M)
  have evalR (x) : R x=polar f castQ e x-(L x+M x)*cubic f castQ e := by
    simp [R,B,A,directionForm,mul_comm]; ring
  have direct (x) (h : L x≠M x) : cubic f castQ x=L x*M x*R x := by
    let p := L x; let q := M x
    have zero (t : K) (ht : cubic f castQ (x+(-t) • e)=0) :
        cubic f castQ x-t*polar f castQ x e+t^2*B x-t^3*A=0 := by
      have exp := expansion f castQ x e (-t)
      change cubic f castQ (x+(-t) • e)=_ at exp
      change cubic f castQ x-t*polar f castQ x e+t^2*polar f castQ e x-t^3*cubic f castQ e=0
      linear_combination ht-exp
    have hp := zero p (rootL x)
    have hq := zero q (rootM x)
    have cancel : (p-q)*(-polar f castQ x e+(p+q)*B x-(p^2+p*q+q^2)*A)=0 := by
      linear_combination hp-hq
    have eq := (mul_eq_zero.mp cancel).resolve_left (sub_ne_zero.mpr h)
    change cubic f castQ x=p*q*(B x-A*(p+q))
    linear_combination hp-p*eq
  intro x; rw [←evalR]
  by_cases h : L x=M x
  · obtain ⟨z,hz⟩ : ∃ z,L z≠M z := by
      by_contra! same
      exact different (LinearMap.ext same)
    have diff (t : K) (non : t≠0) : L (x+t • z)≠M (x+t • z) := by
      simp only [map_add,map_smul,smul_eq_mul,h,ne_eq,add_right_inj,mul_right_inj' non]
      exact hz
    have test (t : K) (non : t≠0) :
        cubic f castQ x+t*polar f castQ x z+t^2*polar f castQ z x+t^3*cubic f castQ z =
        (L x+t*L z)*(M x+t*M z)*(R x+t*R z) := by
      have eq := direct (x+t • z) (diff t non)
      have exp := expansion f castQ x z t
      change cubic f castQ (x+t • z)=_ at exp
      simpa only [map_add,map_smul,smul_eq_mul,exp] using eq
    linear_combination (4*test 1 (by norm_num)+4*test (-1) (by norm_num)-test 2 (by norm_num)-test (-2) (by norm_num))/6
  · exact direct x h

theorem two_roots_radical (f : Objective 4) (e : Vec 4 K) (L M : Vec 4 K →ₗ[K] K)
    (different : L≠M)
    (rootL : ∀ x,cubic f castQ (x+(-(L x)) • e)=0)
    (rootM : ∀ x,cubic f castQ (x+(-(M x)) • e)=0) :
    ∃ a,CubicBoundedRadical.four f=some a := by
  let map : Vec 4 K →ₗ[K] Vec 3 K := LinearMap.pi ![L,M,directionForm f e]
  apply CubicLinearFactor.three_forms_four f map (fun y => y 0*y 1*(y 2-(y 0+y 1)*cubic f castQ e))
  exact two_roots f e L M different rootL rootM

noncomputable def rowMap (a : Vec n K) : Vec n K →ₗ[K] K := ∑ i,a i • LinearMap.proj i
private theorem row_val (a x : Vec n K) : rowMap a x=functional a x := by
  simp only [rowMap,functional,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
private theorem map_func {E : Type*} [Field E] (φ : K →+* E) (a x : Vec n K) :
    φ (functional a x)=functional (φ ∘ a) (φ ∘ x) := by simp [functional]
private theorem map_leading {E : Type*} [Field E] [CharZero E] (φ : K →+* E) (f : Objective n) :
    MvPolynomial.map φ (leading f : Poly n K)=leading f := by
  induction f with
  | nil => simp [leading,cubic,tri]
  | cons p ps ih =>
    change MvPolynomial.map φ (MvPolynomial.C (p.1:K)*atom _ _ _ p.2+leading ps)=
      MvPolynomial.C (p.1:E)*atom _ _ _ p.2+leading ps
    rw [map_add,map_mul,ih,MvPolynomial.map_C,map_ratCast]
    cases p.2 <;> simp [atom]

private theorem graph {E : Type*} [Field E] [CharZero E] (φ : K →+* E) (f : Objective n)
    (a e : Vec n K) (one : functional a e=1)
    (vanish : ∀ x,functional a x=0 → cubic f castQ x=0) :
    ∀ x : Vec n E,cubic f castQ (x+(-(rowMap (φ ∘ a) x)) • (φ ∘ e))=0 := by
  have eq := congrArg (MvPolynomial.map φ) (factor f a e one vanish)
  rw [map_leading,map_mul] at eq
  have m : MvPolynomial.map φ (linear a)=linear (φ ∘ a) := by simp [linear,Function.comp_def]
  rw [m] at eq
  have h : rowMap (φ ∘ a) (φ ∘ e)=1 := by rw [row_val,←map_func,one,map_one]
  intro x; let y := x+(-(rowMap (φ ∘ a) x)) • (φ ∘ e)
  change cubic f castQ y=0
  rw [←eval_leading,eq,map_mul]
  have z : MvPolynomial.eval y (linear (φ ∘ a))=0 := by
    have val : MvPolynomial.eval y (linear (φ ∘ a))=rowMap (φ ∘ a) y := by simp [linear,row_val,functional]
    rw [val]; simp [y,map_add,map_smul,h]
  rw [z,zero_mul]

private noncomputable abbrev embedQ (E : Type*) [Field E] [CharZero E] (q : Vec n ℚ) : Vec n E :=
  (algebraMap ℚ E) ∘ q

theorem graph_algebraic (f : Objective n) (e : Vec n ℚ) (non : cubic f castQ e≠0)
    (a : Vec n ℂ)
    (root : ∀ x,cubic f castQ (x+(-(rowMap a x)) • embedQ ℂ e)=0) (i : Fin n) :
    IsAlgebraic ℚ (a i) := by
  let b : Vec n ℚ := fun j => if j=i then 1 else 0
  have val : rowMap a (embedQ ℂ b)=a i := by
    simp [row_val,functional,embedQ,b,apply_ite (algebraMap ℚ ℂ),mul_ite]
  let A := cubic f castQ e
  let B := polar f castQ e b
  let C := polar f castQ b e
  let D := cubic f castQ b
  let p : Polynomial ℚ := Polynomial.C D-Polynomial.C C*Polynomial.X+
    Polynomial.C B*Polynomial.X^2-Polynomial.C A*Polynomial.X^3
  refine ⟨p,?_,?_⟩
  · intro hz; have coeff := congrArg (fun q : Polynomial ℚ => q.coeff 3) hz
    have lead : -A=0 := by simpa [p,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_X_pow,Polynomial.coeff_C] using coeff
    exact non (neg_eq_zero.mp lead)
  · have ex := expansion f (castQ : ℚ → ℂ) (embedQ ℂ b) (embedQ ℂ e) (-(a i))
    change cubic f castQ (embedQ ℂ b+(-a i) • embedQ ℂ e)=_ at ex
    rw [←val,root,val] at ex
    simp only [embedQ,←CubicSurfaceField.cubic_cast,←CubicSurfaceField.polar_cast] at ex
    simp only [p,Polynomial.aeval_X,Polynomial.aeval_C,map_sub,map_add,map_pow,map_mul]
    dsimp only [A,B,C,D]; linear_combination -ex

def PairAt (f : Objective n) (e : Vec n ℚ) := ∃ L M : Vec n ℂ →ₗ[ℂ] ℂ,L≠M ∧
  (∀ x,cubic f castQ (x+(-(L x)) • embedQ ℂ e)=0) ∧ ∀ x,cubic f castQ (x+(-(M x)) • embedQ ℂ e)=0

open NumberField CubicSurfaceField in
theorem normalized_pair (f : Objective n) (e : Vec n ℚ) (non : cubic f castQ e≠0)
    (a : Vec n ℂ) (one : functional a (embedQ ℂ e)=1)
    (vanish : ∀ x,functional a x=0 → cubic f castQ x=0)
    (ir : Irreducible (leading f : Poly n ℚ)) : PairAt f e := by
  classical
  let root := graph (RingHom.id ℂ) f a (embedQ ℂ e) one vanish
  have base : ∀ x,cubic f castQ (x+(-(rowMap a x)) • embedQ ℂ e)=0 := root
  letI : FiniteDimensional ℚ (coordField a) := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨i,rfl⟩; exact (graph_algebraic f e non a base i).isIntegral)
  letI : NumberField (coordField a) := {}
  have ae : functional (coord a) (embedQ (coordField a) e)=1 := by
    apply (algebraMap (coordField a) ℂ).injective
    rw [map_func,map_one]; exact one
  have av (x : Vec n (coordField a)) (z : functional (coord a) x=0) : cubic f castQ x=0 := by
    apply (algebraMap (coordField a) ℂ).injective
    rw [cubic_cast,map_zero]; apply vanish
    exact (map_func (algebraMap (coordField a) ℂ) (coord a) x).symm.trans (by rw [z,map_zero])
  by_cases rat : ∀ i,∃ q : ℚ,(q:ℂ)=a i
  · choose b hb using rat
    have eq : embedQ ℂ b=a := funext hb
    have units : functional b e=1 := by
      apply (algebraMap ℚ ℂ).injective; rw [map_func,map_one]; simpa only [←eq] using one
    apply (reducible_of_hyperplane f b e units ?_ ir).elim
    intro y hy; apply (algebraMap ℚ ℂ).injective
    rw [cubic_cast,map_zero]; apply vanish; rw [←eq,←map_func,hy,map_zero]
  · let inc := algebraMap (coordField a) ℂ
    obtain ⟨φ,diff⟩ : ∃ φ : coordField a →+* ℂ,φ ∘ coord a≠a := by
      apply Classical.byContradiction
      intro none
      have all (φ : coordField a →+* ℂ) : φ ∘ coord a=a := by
        apply Classical.byContradiction; intro ne; exact none ⟨φ,ne⟩
      have unique (φ : coordField a →+* ℂ) : φ=inc := by
        apply (RingHom.equivRatAlgHom : (_ →+* ℂ) ≃ (_ →ₐ[ℚ] ℂ)).injective
        apply IntermediateField.adjoin_algHom_ext
        rintro _ ⟨i,rfl⟩; exact congrFun (all φ) i
      have degree : Module.finrank ℚ (coordField a)=1 := by
        rw [←Embeddings.card (coordField a) ℂ]; exact Fintype.card_eq_one_iff.mpr ⟨inc,unique⟩
      apply rat; intro i
      have mem : a i∈coordField a := (coord a i).property
      rw [IntermediateField.finrank_eq_one_iff.mp degree] at mem
      exact IntermediateField.mem_bot.mp mem
    have ne : rowMap a≠rowMap (φ ∘ coord a) := by
      intro eq; apply diff; funext i
      let b : Vec n ℂ := fun j => if j=i then 1 else 0
      have val (s : Vec n ℂ) : rowMap s b=s i := by simp [row_val,functional,b,mul_ite]
      exact (val _).symm.trans ((LinearMap.congr_fun eq b).symm.trans (val _))
    refine ⟨_,_,ne,base,?_⟩
    have ee : φ ∘ embedQ (coordField a) e=embedQ ℂ e := by ext i; simp [embedQ,Function.comp_def]
    simpa only [ee] using graph φ f (coord a) (embedQ (coordField a) e) ae av

open NumberField CubicSurfaceField in
theorem normalized_radical (f : Objective 4) (e : Vec 4 ℚ) (non : cubic f castQ e≠0)
    (a : Vec 4 ℂ) (one : functional a (embedQ ℂ e)=1)
    (vanish : ∀ x,functional a x=0 → cubic f castQ x=0)
    (ir : Irreducible (leading f : Poly 4 ℚ)) : ∃ ans,CubicBoundedRadical.four f=some ans := by
  obtain ⟨L,M,ne,r,s⟩ := normalized_pair f e non a one vanish ir
  exact two_roots_radical f (embedQ ℂ e) L M ne r s

open MvPolynomial
private theorem lowDegree (f : Objective n) : (leading f : Poly n K).totalDegree≤3 := by
  induction f with
  | nil => change (0 : Poly n K).totalDegree≤3; simp
  | cons p ps ih =>
    change (C (p.1:K)*atom X X X p.2+leading ps).totalDegree≤3
    apply (totalDegree_add ..).trans (max_le ?_ ih)
    apply (totalDegree_mul ..).trans; rw [totalDegree_C,zero_add]
    cases p.2 with
    | cubic i j k =>
      change ((X i*X j*X k : Poly n K)).totalDegree≤3
      have u := totalDegree_mul (X (R:=K) i) (X j)
      have w := totalDegree_mul (X (R:=K) i*X j) (X k)
      simp only [totalDegree_X] at u w; omega
    | _ => simp [atom]

private theorem linear_atom (s : Fin n →₀ ℕ) (c : K) (hs : s.sum (fun _ k => k)≤1) :
    ∃ (b : K) (L : Vec n K →ₗ[K] K),∀ x,eval x (MvPolynomial.monomial s c)=b+L x := by
  classical
  let l := (Finsupp.toMultiset s).toList
  have len : l.length≤1 := by simpa [l,Finsupp.card_toMultiset] using hs
  have exp : powers l=s := by
    have m := (powers_multiset l).trans (Multiset.coe_toList (Finsupp.toMultiset s))
    simpa using congrArg Multiset.toFinsupp m
  rw [←exp]; generalize l=xs at len ⊢
  cases xs with
  | nil => refine ⟨c,0,fun x => ?_⟩; change eval x (C c)=_; simp
  | cons i xs =>
    cases xs with
    | nil =>
      refine ⟨0,c • LinearMap.proj i,fun x => ?_⟩
      have eq : MvPolynomial.monomial (powers [i]) c=C c*X i := by
        rw [X,C_mul_monomial]; simp [powers]
      rw [eq]; simp
    | cons j js => simp at len

private theorem affinePoly (p : Poly n K) (deg : p.totalDegree≤1) :
    ∃ (b : K) (L : Vec n K →ₗ[K] K),∀ x,eval x p=b+L x := by
  classical
  have pieces (S : Finset (Fin n →₀ ℕ)) (hs : S⊆p.support) :
      ∃ (b : K) (L : Vec n K →ₗ[K] K),∀ x,eval x (∑ t∈S,MvPolynomial.monomial t (coeff t p))=b+L x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,0,by simp⟩
    | @insert t S ht ih =>
      obtain ⟨b,L,base⟩ := ih ((Finset.subset_insert t S).trans hs)
      obtain ⟨d,M,summand⟩ := linear_atom t (coeff t p) ((le_totalDegree (hs (Finset.mem_insert_self ..))).trans deg)
      refine ⟨d+b,M+L,fun x => ?_⟩
      rw [Finset.sum_insert ht,map_add,summand,base,LinearMap.add_apply]; ring
  simpa only [support_sum_monomial_coeff] using pieces p.support (Finset.Subset.refl _)

private theorem cubic_scale (f : Objective n) (s : K) (x : Vec n K) :
    cubic f castQ (s • x)=s^3*cubic f castQ x := by
  induction f with
  | nil => simp [cubic,tri]
  | cons p ps ih =>
    change (p.1:K)*atom _ _ _ p.2+cubic ps castQ _=s^3*((p.1:K)*atom _ _ _ p.2+cubic ps castQ x)
    rw [ih]; cases p.2 <;> simp [atom,Pi.smul_apply,smul_eq_mul] <;> ring

open scoped MonomialOrder in
private theorem factors (f : Objective n) (nz : (leading f : Poly n K)≠0)
    (red : ¬Irreducible (leading f : Poly n K)) :
    ∃ p q : Poly n K,leading f=p*q ∧ p≠0 ∧ ¬IsUnit p ∧ p.totalDegree≤1 := by
  classical
  let F : Poly n K := leading f
  have nu : ¬IsUnit F := by
    intro u; have hu := u.map (eval (0 : Vec n K))
    have c0 : cubic f (castQ : ℚ → K) 0=0 := by simpa using cubic_scale f (0:K) (0 : Vec n K)
    rw [show (eval (0 : Vec n K)) F=cubic f castQ 0 from eval_leading ..,c0] at hu
    exact not_isUnit_zero hu
  have ex : ∃ p q : Poly n K,F=p*q ∧ ¬IsUnit p ∧ ¬IsUnit q := by
    by_contra! all
    apply red; exact ⟨nu,fun p q eq => or_iff_not_imp_left.mpr (all p q eq)⟩
  obtain ⟨p,q,eq,pn,qn⟩ := ex
  have p0 : p≠0 := by rintro rfl; exact nz (eq.trans (zero_mul q))
  have q0 : q≠0 := by rintro rfl; exact nz (eq.trans (mul_zero p))
  have positive (g : Poly n K) (ne : g≠0) (un : ¬IsUnit g) : 0<g.totalDegree := by
    by_contra! no; have id := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero no)
    have c : coeff 0 g≠0 := by intro zero; rw [zero,map_zero] at id; exact ne id
    exact un (id ▸ (isUnit_iff_ne_zero.mpr c).map C)
  have dp := positive p p0 pn; have dq := positive q q0 qn
  have deg := lowDegree (K:=K) f; change F.totalDegree≤3 at deg
  rw [eq,←degree_degLexDegree,MonomialOrder.degree_mul (m:=MonomialOrder.degLex) p0 q0,
    Finsupp.degree_add,degree_degLexDegree,degree_degLexDegree] at deg
  by_cases h : p.totalDegree≤1
  · exact ⟨p,q,eq,p0,pn,h⟩
  · exact ⟨q,p,eq.trans (mul_comm ..),q0,qn,by omega⟩

private theorem linear_component (f : Objective n) (nz : (leading f : Poly n K)≠0)
    (red : ¬Irreducible (leading f : Poly n K)) :
    ∃ L : Vec n K →ₗ[K] K,L≠0 ∧ ∀ x,L x=0 → cubic f castQ x=0 := by
  classical
  obtain ⟨p,q,eq,p0,nu,deg⟩ := factors f nz red
  obtain ⟨b,L,pos⟩ := affinePoly p deg
  have lne : L≠0 := by
    rintro rfl; have const : p=C b := MvPolynomial.funext (fun x => by simp [pos])
    have bn : b≠0 := by intro h; rw [h,map_zero] at const; exact p0 const
    exact nu (const ▸ (isUnit_iff_ne_zero.mpr bn).map C)
  have val (x) : cubic f castQ x=(b+L x)*eval x q := by rw [←eval_leading,eq,map_mul,pos]
  have b0 : b=0 := by
    by_contra bn
    have s : p-C b≠0 := by
      intro zz; have he := sub_eq_zero.mp zz; apply lne; apply LinearMap.ext
      intro x; have h := pos x; rw [he,eval_C] at h
      change L x=0; linear_combination -h
    obtain ⟨x,hx⟩ : ∃ x : Vec n K,eval x ((leading f : Poly n K)*(p-C b))≠0 := by
      by_contra! hz; exact (mul_ne_zero nz s) (MvPolynomial.funext (fun x => by simp [hz]))
    rw [map_mul,map_sub,eval_C,pos,eval_leading] at hx
    have lf : L x≠0 := by intro h; simp [h] at hx
    let t := -b/L x
    have nz' : t≠0 := div_ne_zero (neg_ne_zero.mpr bn) lf
    have cancel : b+L (t • x)=0 := by simp [map_smul,smul_eq_mul,t,div_mul_cancel₀ _ lf]
    have H := val (t • x)
    rw [cubic_scale,cancel,zero_mul] at H
    exact hx (by rw [(mul_eq_zero.mp H).resolve_left (pow_ne_zero 3 nz'),zero_mul])
  exact ⟨L,lne,fun x h => by rw [val,b0,h,zero_add,zero_mul]⟩

theorem geometric_pair_at (f : Objective n) (ir : Irreducible (leading f : Poly n ℚ))
    (red : ¬Irreducible (leading f : Poly n ℂ)) (e : Vec n ℚ) (non : cubic f castQ e≠0) : PairAt f e := by
  classical
  have nzC : cubic f castQ (embedQ ℂ e)≠0 := by
    rw [show cubic f castQ (embedQ ℂ e)=(algebraMap ℚ ℂ) (cubic f castQ e) from (CubicSurfaceField.cubic_cast ..).symm]
    exact (map_ne_zero _).mpr non
  have nz : (leading f : Poly n ℂ)≠0 := by
    intro h; apply nzC; rw [←eval_leading,h,map_zero]
  obtain ⟨L,_,vanish⟩ := linear_component f nz red
  have denom : L (embedQ ℂ e)≠0 := fun h => nzC (vanish _ h)
  let a (i : Fin n) := L ((Pi.basisFun ℂ (Fin n)) i)/L (embedQ ℂ e)
  have val (x) : functional a x=L x/L (embedQ ℂ e) := by
    have h := congrArg L ((Pi.basisFun ℂ (Fin n)).sum_repr x)
    simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] at h
    rw [←h]; simp only [functional,a,Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _; ring
  apply normalized_pair f e non a (by rw [val,div_self denom]) _ ir
  intro x h; exact vanish x ((div_eq_zero_iff.mp (val x ▸ h)).resolve_right denom)

theorem geometric_radical (f : Objective 4) (ir : Irreducible (leading f : Poly 4 ℚ))
    (red : ¬Irreducible (leading f : Poly 4 ℂ)) : ∃ ans,CubicBoundedRadical.four f=some ans := by
  obtain ⟨e,non⟩ : ∃ e : Vec 4 ℚ,cubic f castQ e≠0 := by
    by_contra! h; exact ir.ne_zero (MvPolynomial.funext (fun x => by rw [eval_leading,h,map_zero]))
  obtain ⟨L,M,ne,r,s⟩ := geometric_pair_at f ir red e non
  exact two_roots_radical f (embedQ ℂ e) L M ne r s

theorem geometric_product (f : Objective n) (ir : Irreducible (leading f : Poly n ℚ))
    (red : ¬Irreducible (leading f : Poly n ℂ)) :
    ∃ L M N : Vec n ℂ →ₗ[ℂ] ℂ,∀ x,cubic f castQ x=L x*M x*N x := by
  obtain ⟨e,non⟩ : ∃ e : Vec n ℚ,cubic f castQ e≠0 := by
    by_contra! h; exact ir.ne_zero (MvPolynomial.funext (fun x => by rw [eval_leading,h,map_zero]))
  obtain ⟨L,M,ne,r,s⟩ := geometric_pair_at f ir red e non
  let v := embedQ ℂ e
  let N := directionForm f v-(cubic f castQ v) • (L+M)
  refine ⟨L,M,N,fun x => ?_⟩
  rw [two_roots f v L M ne r s x]
  simp [N,directionForm,mul_comm,mul_add]

/-- Necessary conditions on the only four-coordinate cell obstruction left
in the raw search. Both the lattice step and the measured affine difference
use the original pulled-back objective, including its lower-degree terms. -/
def CoupledFacet (f : Objective 4) : Prop :=
  ∃ (k : Fin 4) (s : Point 4) (a : ℚ) (p : TernaryQuadratic.Aff 4) (d : Vec 4 ℝ)
    (_ : NumberField (CubicSurfaceField.coordField d)),
    CubicScalarDifference.DifferenceData f k s a p ∧
    Module.finrank ℚ (CubicSurfaceField.coordField d)=3 ∧ TernaryLeading.face d ∧ singular f d ∧ d k=0 ∧
    (∑ i,(p.a i:ℝ)*d i)≠0 ∧ ∃ i,i≠k ∧ 0<p.a i

attribute [local irreducible] CubicBoundedRadical.four

theorem cell_alternatives (f : Objective 4) (no : CubicBoundedRadical.four f=none) :
    CubicFourSearch.Geometry f ∨ (Irreducible (leading f : Poly 4 ℂ) ∧ CoupledFacet f) := by
  by_cases ir : Irreducible (leading f : Poly 4 ℚ)
  · by_cases abs : Irreducible (leading f : Poly 4 ℂ)
    · exact (CubicScalarDifference.geometry_or_nonzero_coupling f abs no).imp_right (fun h => ⟨abs,h⟩)
    · obtain ⟨ans,ok⟩ := geometric_radical f ir abs; rw [no] at ok; contradiction
  · exact Or.inl (CubicLinearFactor.reducible_geometry f ir)

open IntegerMonoidCover CubicOrthantReduction EndToEndManuscriptVerification in
theorem raw_complete {m n} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cs : PolyCoeffs n) (rank : recessionRank A≤4)
    (residual : ∀ c∈cover (matrixInequalities A b),∀ e : c.rays.length=4,
      let f : Objective 4 := e ▸ pullback c (coeffsToObjective cs)
      CubicBoundedRadical.four f=none → Irreducible (leading f : Poly 4 ℂ) →
      CoupledFacet f → CubicFourSearch.Geometry f) :
    ∃ N,∀ k≥N,∃ a,CubicFourSearch.fromCoeffs A b cs k=some a := by
  apply CubicFourSearch.fromCoeffs_complete A b cs rank
  intro c hc e; dsimp only; intro no
  exact (cell_alternatives _ no).elim id (fun h => residual c hc e no h.1 h.2)

end CubicHyperplaneConjugacy

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicHyperplaneConjugacy.two_roots,
    `CubicHyperplaneConjugacy.two_roots_radical,
    `CubicHyperplaneConjugacy.graph_algebraic,
    `CubicHyperplaneConjugacy.normalized_radical,
    `CubicHyperplaneConjugacy.geometric_radical,
    `CubicHyperplaneConjugacy.cell_alternatives,
    `CubicHyperplaneConjugacy.raw_complete]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
