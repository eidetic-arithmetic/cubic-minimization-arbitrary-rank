import CubicFourSearch
import CubicGeometricRadical
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! Rational linear factors of copositive cubics give rational stationary
strata on every orthant face. -/
namespace CubicLinearFactor
open CubicPolyhedra CubicSingularJoins CubicTwoControlCones CubicCriticalTail
open CubicBoundaryComparison CubicBoundaryEscape CubicSecondOrder TernaryLeading
open Filter Topology
variable {n : ℕ}
abbrev Row (n : ℕ) := Fin n → ℚ
abbrev Mat (n : ℕ) := Fin n → Row n
abbrev V (n : ℕ) := Fin n → ℝ
def lin (a : Row n) (x : V n) := ∑ i,(a i:ℝ)*x i
def bil (G : Mat n) (x y : V n) := ∑ i,x i*lin (G i) y
def unit (i : Fin n) : Row n := fun j => if j=i then 1 else 0
def real (a : Row n) : V n := fun i => a i
def row (G : Mat n) (v : Row n) (j : Fin n) : ℚ := ∑ i,v i*G i j

private theorem eval_unit (a : Row n) (i : Fin n) : lin a (real (unit i))=a i := by
  simp [lin,real,unit,mul_ite,apply_ite Rat.cast]
private theorem unit_eval (i : Fin n) (x : V n) : lin (unit i) x=x i := by
  simp [lin,real,unit,ite_mul,apply_ite Rat.cast]
private theorem eval_row (G : Mat n) (v : Row n) (x : V n) : lin (row G v) x=bil G (real v) x := by
  simp only [lin,row,bil,real,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
private theorem bilateral (G : Mat n) (sym : ∀ i j,G i j=G j i) (x y : V n) :
    bil G x y=bil G y x := by
  unfold bil lin; simp only [Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; rw [sym j i]; ring

private theorem lin_path (a : Row n) (x w : V n) (t : ℝ) :
    lin a (fun i => x i+t*w i)=lin a x+t*lin a w := by
  simp [lin,mul_add,mul_left_comm (a _:ℝ) t,Finset.sum_add_distrib,Finset.mul_sum]

private theorem bil_path (G : Mat n) (sym : ∀ i j,G i j=G j i) (x w : V n) (t : ℝ) :
    bil G (fun i => x i+t*w i) (fun i => x i+t*w i)=
      bil G x x+2*t*bil G w x+t^2*bil G w w := by
  have h : bil G (fun i => x i+t*w i) (fun i => x i+t*w i)=
      bil G x x+t*bil G x w+t*bil G w x+t^2*bil G w w := by
    simp only [bil,lin_path,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h,bilateral G sym x w]; ring

def Shape (f : Objective (n+1)) (a : Row (n+1)) (G : Mat (n+1)) :=
  ∀ x : Space n,form f x=lin a x*bil G x x

theorem polar_formula {f : Objective (n+1)} {a : Row (n+1)} {G : Mat (n+1)}
    (shape : Shape f a G) (sym : ∀ i j,G i j=G j i) (x w : Space n) :
    polar f castQ x w=lin a w*bil G x x+2*lin a x*bil G w x := by
  have d := derivative f x w
  have eq : (fun t : ℝ => form f (fun i => x i+t*w i))=
      fun t => (lin a x+t*lin a w)*(bil G x x+2*t*bil G w x+t^2*bil G w w) := by
    funext t; rw [shape,lin_path,bil_path G sym]
  rw [eq] at d
  have dh : HasDerivAt (fun t : ℝ => (lin a x+t*lin a w)*(bil G x x+2*t*bil G w x+t^2*bil G w w))
      (lin a w*bil G x x+2*lin a x*bil G w x) 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).mul_const (lin a w)).const_add _).mul
      (((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (bil G w x)).const_add _).add
        (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (bil G w w)))) using 1 <;> simp <;> ring
  exact (derivative_polar f x w).symm.trans (d.unique dh)

private theorem one_side {f : Objective (n+1)} {a : Row (n+1)} {G : Mat (n+1)}
    (shape : Shape f a G) (sym : ∀ i j,G i j=G j i) (hc : copositive f)
    (x : Space n) (nn : ∀ i,0≤x i) (zero : lin a x=0) (k : Fin (n+1)) :
    0≤(a k:ℝ)*bil G x x := by
  have zz : form f x=0 := by rw [shape,zero,zero_mul]
  have inward := inward_nonneg f hc nn (u:=real (unit k)) (fun i => by simp [real,unit]; split <;> norm_num) zz
  rwa [derivative_polar,polar_formula shape sym,zero,eval_unit,mul_zero,zero_mul,add_zero] at inward

private theorem tangent {f : Objective (n+1)} {a : Row (n+1)} {G : Mat (n+1)}
    (shape : Shape f a G) (sym : ∀ i j,G i j=G j i) (hc : copositive f) (k : Fin (n+1)) (ak : a k≠0)
    (x w : Space n) (nn : ∀ i,0≤x i) (lx : lin a x=0) (qx : bil G x x=0)
    (lw : lin a w=0) (supp : ∀ i,x i=0 → w i=0) : bil G w x=0 := by
  have near : ∀ᶠ t : ℝ in 𝓝 0,∀ i,0≤x i+t*w i := by
    apply eventually_all.mpr; intro i
    by_cases z : x i=0
    · simp [z,supp i z]
    · have pos := lt_of_le_of_ne (nn i) (Ne.symm z)
      have cont : Continuous (fun t : ℝ => x i+t*w i) := by fun_prop
      exact (cont.continuousAt.eventually (lt_mem_nhds (by simpa using pos : 0<x i+0*w i))).mono (fun _ h => h.le)
  have loc : IsLocalMin (fun t : ℝ => (a k:ℝ)*(2*t*bil G w x+t^2*bil G w w)) 0 := by
    filter_upwards [near] with t ht
    have le := one_side shape sym hc _ ht (by rw [lin_path,lx,lw,mul_zero,add_zero]) k
    simpa [bil_path G sym,lx,qx] using le
  have dh : HasDerivAt (fun t : ℝ => (a k:ℝ)*(2*t*bil G w x+t^2*bil G w w))
      ((a k:ℝ)*(2*bil G w x)) 0 := by
    convert (((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (bil G w x)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (bil G w w))).const_mul (a k:ℝ)) using 1 <;> simp <;> ring
  have z := loc.hasDerivAt_eq_zero dh
  rcases mul_eq_zero.mp z with h|h
  · exact (ak (by exact_mod_cast h)).elim
  · linarith

private theorem bil_unit (G : Mat n) (i : Fin n) (x : V n) :
    bil G (real (unit i)) x=lin (G i) x := by simp [bil,real,unit,apply_ite Rat.cast,ite_mul]

private theorem lin_row_sub (a b : Row n) (t : ℚ) (x : V n) :
    lin (a-t • b) x=lin a x-t*lin b x := by
  simp [lin,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

private theorem choice_axis (a : Row n) (x : V n) :
    ∃ b : Row n,(∀ i,x i=0 → b i=0) ∧ ∀ i,0<x i → (a i:ℝ)*(1-lin a (real b))=0 := by
  classical
  by_cases active : ∃ k,0<x k ∧ a k≠0
  · obtain ⟨k,hk,ak⟩ := active
    let b : Row n := fun i => if i=k then (a k)⁻¹ else 0
    have lb : lin a (real b)=1 := by
      simp [lin,real,b,apply_ite Rat.cast,mul_ite,ak]
    refine ⟨b,fun i hi => ?_,by simp [lb]⟩
    have neq : i≠k := by rintro rfl; exact hk.ne' hi
    simp [b,neq]
  · refine ⟨0,by simp,fun i hi => ?_⟩
    have zero : a i=0 := Classical.byContradiction (fun h => active ⟨i,hi,h⟩)
    simp [zero]

private theorem singular_of_both {f : Objective (n+1)} {a : Row (n+1)} {G : Mat (n+1)}
    (shape : Shape f a G) (sym : ∀ i j,G i j=G j i) (y : Space n)
    (ly : lin a y=0) (qy : bil G y y=0) : singular f y := by
  intro w; rw [polar_formula shape sym,ly,qy]; ring

/-- The homogeneous singular point on each open face belongs to a rational
linear space consisting entirely of singular points. -/
theorem stationary_kernel {f : Objective (n+1)} {a : Row (n+1)} {G : Mat (n+1)}
    (shape : Shape f a G) (sym : ∀ i j,G i j=G j i) (hc : copositive f)
    (x : Space n) (nn : ∀ i,0≤x i) (sg : singular f x) :
    ∃ R : List (Row (n+1)),x∈kernelOf R ∧ ∀ y∈kernelOf R,singular f y := by
  classical
  by_cases az : a=0
  · subst a; refine ⟨[],by simp [kernelOf],fun y _ w => ?_⟩
    simp [polar_formula shape sym,lin]
  obtain ⟨k,ak⟩ : ∃ k,a k≠0 := by by_contra! h; exact az (funext h)
  have zero : lin a x*bil G x x=0 := by rw [←shape, same_form, value_at_singular f x sg]
  by_cases lx : lin a x=0
  · have qx : bil G x x=0 := by
      have h := sg (real (unit k)); rw [polar_formula shape sym,eval_unit,lx] at h
      simpa [ak] using h
    obtain ⟨b,bs,proj⟩ := choice_axis a x
    let base := row G b
    let eqn (i : Fin (n+1)) : Row (n+1) := if 0<x i then G i-a i • base else unit i
    let R := a :: (List.finRange (n+1)).map eqn
    have rows (y : Space n) : y∈kernelOf R ↔ lin a y=0 ∧ ∀ i,lin (eqn i) y=0 := by
      change (∀ l∈a :: (List.finRange (n+1)).map eqn,lin l y=0) ↔ _
      simp
    refine ⟨R,(rows x).2 ⟨lx,fun i => ?_⟩,fun y hy => ?_⟩
    · by_cases pos : 0<x i
      · let w : Space n := fun j => real (unit i) j+(-(a i:ℝ))*real b j
        have lw : lin a w=0 := by
          rw [show lin a w=lin a (real (unit i))+(-(a i:ℝ))*lin a (real b) from lin_path ..,eval_unit]
          linarith only [proj i pos]
        have sw (j) (hj : x j=0) : w j=0 := by
          have ji : j≠i := by rintro rfl; exact pos.ne' hj
          simp [w,real,unit,ji,bs j hj]
        have tan := tangent shape sym hc k ak x w nn lx qx lw sw
        have bw : bil G w x=bil G (real (unit i)) x+(-(a i:ℝ))*bil G (real b) x := by
          simp only [bil,w,Finset.mul_sum,←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [bw,bil_unit,←eval_row] at tan
        simp only [eqn,if_pos pos,lin_row_sub]; dsimp [base]; linarith
      · simp [eqn,pos,unit_eval,le_antisymm (le_of_not_gt pos) (nn i)]
    · obtain ⟨ly,eqs⟩ := (rows y).1 hy
      apply singular_of_both shape sym y ly
      have one (i) : y i*lin (G i) y=((a i:ℝ)*y i)*lin base y := by
        by_cases pos : 0<x i
        · have h := eqs i; simp only [eqn,if_pos pos,lin_row_sub,sub_eq_zero] at h; rw [h]; ring
        · have h := eqs i; simp only [eqn,if_neg pos,unit_eval] at h; simp [h]
      simp only [bil,one,←Finset.sum_mul]
      change lin a y*lin base y=0; rw [ly,zero_mul]
  · have qx := (mul_eq_zero.mp zero).resolve_left lx
    let R := (List.finRange (n+1)).map G
    have rows (y : Space n) : y∈kernelOf R ↔ ∀ i,lin (G i) y=0 := by
      change (∀ l∈(List.finRange (n+1)).map G,lin l y=0) ↔ _; simp
    refine ⟨R,(rows x).2 (fun i => ?_),fun y hy w => ?_⟩
    · have h := sg (real (unit i)); rw [polar_formula shape sym,qx,bil_unit] at h
      rcases mul_eq_zero.mp (by simpa using h : 2*lin a x*lin (G i) x=0) with bad|good
      · exact (lx (by linarith)).elim
      · exact good
    · have g := (rows y).1 hy
      have all (w : Space n) : bil G w y=0 := by simp [bil,g]
      simp [polar_formula shape sym,all]

theorem rational_cones {f : Objective (n+1)} {a : Row (n+1)} {G : Mat (n+1)}
    (shape : Shape f a G) (sym : ∀ i j,G i j=G j i) (hc : copositive f) :
    CubicPolyhedralSingularCone.rationalCones f := by
  apply cones_of_kernels; intro x hx
  exact stationary_kernel shape sym hc x (fun i => (hx.1.1 i).1)
    (fun w => (derivative_polar ..).symm.trans (hx.2.2.1 w))

/-- No factor or cone certificate is supplied to the finite raw search.
A rational linear-times-quadratic identity suffices for eventual success. -/
theorem search_geometry {f : Objective 4} {a : Row 4} {G : Mat 4}
    (shape : Shape f a G) (sym : ∀ i j,G i j=G j i) : CubicFourSearch.Geometry f := by
  classical
  intro hc
  by_cases reg : CubicRegularBoundary.regular f
  · exact Or.inl reg
  · unfold CubicRegularBoundary.regular at reg; push_neg at reg
    obtain ⟨x,hx,_,diff⟩ := reg
    have sg : singular f x := fun w => (derivative_polar ..).symm.trans (diff w)
    obtain ⟨R,mem,all⟩ := stationary_kernel shape sym hc x (fun i => (hx.1 i).1) sg
    obtain ⟨v,hv,nv,supp⟩ := support_ray R x mem (fun i => (hx.1 i).1)
    obtain ⟨k,hk⟩ := hx.2
    exact Or.inr (Or.inr (Or.inl ⟨⟨v,nv,⟨k,(supp k).mpr (hk ▸ zero_lt_one)⟩,all _ hv⟩,
      CubicPolyhedralSingularCone.witness f (rational_cones shape sym hc)⟩))


open MvPolynomial
private def entry (c : ℚ) (i j : Fin n) : Mat n :=
  fun u v => if u=i then (if v=j then c else 0) else 0
private theorem bil_entry (c : ℚ) (i j : Fin n) (x : V n) :
    bil (entry c i j) x x=c*x i*x j := by
  simp [bil,lin,entry,apply_ite Rat.cast,ite_mul,Finset.sum_ite_irrel,mul_ite]; ring
private theorem lin_add (a b : Row n) (x : V n) :
    lin (a+b) x=lin a x+lin b x := by simp [lin,add_mul,Finset.sum_add_distrib]
private theorem bil_add (G H : Mat n) (x : V n) :
    bil (G+H) x x=bil G x x+bil H x x := by simp [bil,lin_add,mul_add,Finset.sum_add_distrib]
private theorem atom_coeffs (s : Fin n →₀ ℕ) (d : ℕ) (hs : s.sum (fun _ k => k)≤d)
    (hd : d≤2) (c : ℚ) :
    ∃ b : ℚ,∃ a : Row n,∃ G : Mat n,(d≤1 → G=0) ∧ ∀ x : V n,
      aeval x (MvPolynomial.monomial s c)=(b:ℝ)+lin a x+bil G x x := by
  classical
  let l := (Finsupp.toMultiset s).toList
  have len : l.length≤d := by simpa [l,Finsupp.card_toMultiset] using hs
  have exp : powers l=s := by
    have m := (powers_multiset l).trans (Multiset.coe_toList (Finsupp.toMultiset s))
    simpa using congrArg Multiset.toFinsupp m
  have poly : MvPolynomial.monomial s c=C c*(l.map (X (R:=ℚ))).prod := by
    rw [powers_product,exp,C_mul_monomial,mul_one]
  rw [poly]
  generalize l=xs at len ⊢
  cases xs with
  | nil => exact ⟨c,0,0,fun _ => rfl,by simp [lin,bil]⟩
  | cons i xs =>
    cases xs with
    | nil =>
      exact ⟨0,c • unit i,0,fun _ => rfl,by
        intro x; simp [lin,bil,unit,smul_eq_mul,apply_ite Rat.cast,mul_ite,ite_mul]⟩
    | cons j xs =>
      cases xs with
      | nil =>
        exact ⟨0,0,entry c i j,by simp at len; omega,by
          intro x; simp [lin,bil_entry]; ring⟩
      | cons k xs => simp at len; omega

private theorem coefficient_data (p : MvPolynomial (Fin n) ℚ) (d : ℕ) (hp : p.totalDegree≤d) (hd : d≤2) :
    ∃ b : ℚ,∃ a : Row n,∃ G : Mat n,(d≤1 → G=0) ∧ ∀ x : V n,aeval x p=(b:ℝ)+lin a x+bil G x x := by
  classical
  have parts (S : Finset (Fin n →₀ ℕ)) (hs : S⊆p.support) :
      ∃ b : ℚ,∃ a : Row n,∃ G : Mat n,(d≤1 → G=0) ∧ ∀ x : V n,
      aeval x (∑ s∈S,MvPolynomial.monomial s (coeff s p))=(b:ℝ)+lin a x+bil G x x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,0,0,fun _ => rfl,by simp [lin,bil]⟩
    | @insert s S h ih =>
      obtain ⟨b,a,G,z,val⟩ := ih ((Finset.subset_insert s S).trans hs)
      obtain ⟨c,t,H,nul,v⟩ := atom_coeffs s d ((le_totalDegree (hs (Finset.mem_insert_self ..))).trans hp) hd (coeff s p)
      refine ⟨c+b,t+a,H+G,fun le => by rw [nul le,z le,add_zero],fun x => ?_⟩
      rw [Finset.sum_insert h,map_add,v,val,lin_add,bil_add,Rat.cast_add]; ring
  simpa only [support_sum_monomial_coeff] using parts p.support (Finset.Subset.refl _)

private def symmetrize (G : Mat n) : Mat n := fun i j => (G i j+G j i)/2
private theorem sym_value (G : Mat n) (x : V n) :
    bil (symmetrize G) x x=bil G x x := by
  have transpose : (∑ i,∑ j,x i*((G j i:ℝ)*x j))=bil G x x := by
    rw [Finset.sum_comm]; simp only [bil,lin,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  have e : 2*bil (symmetrize G) x x=bil G x x+∑ i,∑ j,x i*((G j i:ℝ)*x j) := by
    simp only [bil,lin,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    simp [symmetrize]; ring
  rw [transpose] at e; linarith

private theorem leading_eval (f : Objective (n+1)) (x : Space n) :
    aeval x (leading f : Poly (n+1) ℚ)=form f x := by
  induction f with
  | nil => simp [leading,cubic,tri,form]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change aeval x (C c*atom X X X m+leading ts)=(c:ℝ)*monH m x+form ts x
    rw [map_add,map_mul,ih]; cases m <;> simp [atom,monH]
private theorem lead_degree (f : Objective (n+1)) : (leading f : Poly (n+1) ℚ).totalDegree≤3 := by
  have h : asPolynomial (CubicRegularBoundary.homogeneous f)=leading f := by
    induction f with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨c,m⟩ := t
      change asPolynomial (CubicRegularBoundary.homogeneous ((c,m)::ts))=C c*atom X X X m+leading ts
      cases m <;> simp [CubicRegularBoundary.homogeneous,asPolynomial,atom,Monomial.asPolynomial] at ih ⊢ <;> try rw [ih]
  rw [←h]; apply encoding_sound

private theorem shape_of_pair (f : Objective (n+1)) (p q : Poly (n+1) ℚ) (eq : leading f=p*q)
    (hp : p.totalDegree≤1) (hq : q.totalDegree≤2) : ∃ a G,Shape f a G ∧ ∀ i j,G i j=G j i := by
  obtain ⟨b,a,P,hP,hp'⟩ := coefficient_data p 1 hp (by decide)
  obtain ⟨c,a',Q,_,hq'⟩ := coefficient_data q 2 hq (by decide)
  have p0 := hP le_rfl
  let G := symmetrize Q
  have sym (i j) : G i j=G j i := by simp [G,symmetrize,add_comm]
  refine ⟨a,G,?_,sym⟩
  intro x
  have lin_s (a : Row (n+1)) (t : ℝ) : lin a (fun i => t*x i)=t*lin a x := by
    simpa [lin] using lin_path a 0 x t
  have bil_s (t : ℝ) : bil G (fun i => t*x i) (fun i => t*x i)=t^2*bil G x x := by
    simpa [bil,lin] using bil_path G sym 0 x t
  have h (t : ℝ) : t^3*form f x=((b:ℝ)+t*lin a x)*((c:ℝ)+t*lin a' x+t^2*bil G x x) := by
    rw [←form_scale,←leading_eval,eq,map_mul,hp',hq',p0]
    have z (y : Space n) : bil 0 y y=0 := by simp [bil,lin]
    rw [z,add_zero,←sym_value Q,lin_s,lin_s,bil_s]
  linear_combination (h 2-3*h 1+3*h 0-h (-1))/6

open scoped MonomialOrder in
theorem reducible_shape (f : Objective (n+1)) (red : ¬Irreducible (leading f : Poly (n+1) ℚ)) :
    ∃ a G,Shape f a G ∧ ∀ i j,G i j=G j i := by
  classical
  let C₀ : Poly (n+1) ℚ := leading f
  by_cases zero : C₀=0
  · refine ⟨0,0,fun x => ?_,by simp⟩
    rw [←leading_eval,show (leading f : Poly (n+1) ℚ)=0 from zero]; simp [lin,bil]
  have no : ¬IsUnit C₀ := by
    intro u
    have h := u.map (aeval (0 : Space n))
    have e : form f 0=0 := by have h := form_scale f 0 0; simpa using h
    rw [show aeval (0 : Space n) C₀=form f 0 from leading_eval ..,e] at h
    exact not_isUnit_zero h
  have pair : ∃ p q : Poly (n+1) ℚ,C₀=p*q ∧ ¬IsUnit p ∧ ¬IsUnit q := by
    by_contra! h
    apply red
    exact ⟨no,fun p q eq => or_iff_not_imp_left.mpr (h p q eq)⟩
  obtain ⟨p,q,eq,np,nq⟩ := pair
  have pn : p≠0 := by rintro rfl; simp_all
  have qn : q≠0 := by rintro rfl; simp_all
  have positive (g : Poly (n+1) ℚ) (nz : g≠0) (nu : ¬IsUnit g) : 0<g.totalDegree := by
    by_contra! bad
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero bad)
    have nc : coeff 0 g≠0 := by intro h; rw [h,map_zero] at e; exact nz e
    exact nu (e ▸ (isUnit_iff_ne_zero.mpr nc).map C)
  have pp := positive p pn np
  have qp := positive q qn nq
  have deg : p.totalDegree+q.totalDegree≤3 := by
    have h := lead_degree f
    change C₀.totalDegree≤3 at h
    rw [eq,←degree_degLexDegree,MonomialOrder.degree_mul (m:=MonomialOrder.degLex) pn qn,Finsupp.degree_add,degree_degLexDegree,degree_degLexDegree] at h
    exact h
  by_cases first : p.totalDegree≤1
  · exact shape_of_pair f p q eq first (by omega)
  · exact shape_of_pair f q p (eq.trans (mul_comm ..)) (by omega) (by omega)

theorem reducible_geometry (f : Objective 4) (red : ¬Irreducible (leading f : Poly 4 ℚ)) :
    CubicFourSearch.Geometry f := by
  obtain ⟨a,G,shape,sym⟩ := reducible_shape f red
  exact search_geometry shape sym

open IntegerMonoidCover CubicOrthantReduction EndToEndManuscriptVerification in
theorem raw_complete {m n} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cs : PolyCoeffs n) (rank : recessionRank A≤4)
    (remaining : ∀ c∈cover (matrixInequalities A b),∀ e : c.rays.length=4,
      let f : Objective 4 := e ▸ pullback c (coeffsToObjective cs)
      CubicBoundedRadical.four f=none → Irreducible (leading f : Poly 4 ℚ) →
        CubicFourSearch.Geometry f) :
    ∃ N,∀ k≥N,∃ a,CubicFourSearch.fromCoeffs A b cs k=some a := by
  apply CubicFourSearch.fromCoeffs_complete A b cs rank
  intro c hc e
  dsimp only
  intro none
  let f : Objective 4 := e ▸ pullback c (coeffsToObjective cs)
  by_cases hir : Irreducible (leading f : Poly 4 ℚ)
  · exact remaining c hc e none hir
  · exact reducible_geometry f hir

/-- A leading form depending on fewer than n linear coordinates over any
characteristic-zero field has a nonzero rational direction. -/
theorem compressed_kernel {K : Type*} [Field K] [CharZero K] {k n : ℕ}
    (f : Objective n) (L : Vec n K →ₗ[K] Vec k K) (small : k<n)
    (fibres : ∀ x y,L x=L y → cubic f castQ x=cubic f castQ y) :
    ∃ v : Vec n ℚ,v≠0 ∧ CubicRadicalKernel.InKernel f v := by
  have dim : Module.finrank K (Vec k K)<Module.finrank K (Vec n K) := by simpa [Vec]
  obtain ⟨v,mem,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=L) dim)
  have kv : L v=0 := mem
  apply CubicGeometricRadical.descend f v nz
  intro x
  have h (t : K) : t*polar f castQ x v+t^2*polar f castQ v x+t^3*cubic f castQ v=0 := by
    have eq := fibres (x+t • v) x (by simp [kv])
    change cubic f castQ (fun i => x i+t*v i)=_ at eq
    rw [expansion] at eq; linear_combination eq
  have c0 : cubic f castQ v=0 := by
    rw [fibres v 0 (by simp [kv])]
    unfold cubic tri
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    cases p.2 <;> simp [atom]
  linear_combination (h 1-h (-1))/2-c0

attribute [local irreducible] CubicBoundedRadical.four CubicFourSearch.fromCoeffs

open CubicBoundedRadical in
theorem three_forms_four {K : Type*} [Field K] [CharZero K] (f : Objective 4)
    (L : Vec 4 K →ₗ[K] Vec 3 K) (g : Vec 3 K → K)
    (rep : ∀ x,cubic f castQ x=g (L x)) : ∃ a,four f=some a := by
  obtain ⟨v,ne,rad⟩ := compressed_kernel f L (by decide) (fun x y h => by rw [rep,rep,h])
  cases h : four f with
  | none => have spec := four_correct f; rw [h] at spec; exact (ne (spec v rad)).elim
  | some a => exact ⟨a,rfl⟩

open IntegerMonoidCover CubicOrthantReduction EndToEndManuscriptVerification
private def ray (c : Cell n) (i : Fin c.rays.length) : Row n := fun j => c.rays.get i j
private def pullRow (c : Cell n) (a : Row n) : Row c.rays.length :=
  fun i => ∑ j,a j*ray c i j

private theorem pull_lin (c : Cell n) (a : Row n) (x : V c.rays.length) :
    lin a (OrthantRayTransfer.linear c x)=lin (pullRow c a) x := by
  simp only [lin,OrthantRayTransfer.linear,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    vector_get,realVec,pullRow,ray,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

/-- A rational linear-times-quadratic leading form survives every affine
monoid cell pullback, including a lower-dimensional restriction on which it vanishes. -/
theorem pullback_shape {f : Objective (n+1)} {a : Row (n+1)} {G : Mat (n+1)}
    (shape : Shape f a G) (c : Cell (n+1)) :
    ∃ b H, (∀ x,form (pullback c f) x=lin b x*bil H x x) ∧ ∀ i j,H i j=H j i := by
  let H : Mat c.rays.length := fun i => pullRow c (row G (ray c i))
  refine ⟨pullRow c a,symmetrize H,fun x => ?_,fun i j => by simp [symmetrize,add_comm]⟩
  rw [TernaryCoerciveCells.leading_pullback,shape,pull_lin,sym_value H]
  congr 1
  have h (i : Fin c.rays.length) : lin (H i) x=bil G (real (ray c i)) (OrthantRayTransfer.linear c x) := by
    rw [←eval_row,←pull_lin]
  change _=∑ i,x i*lin (H i) x
  simp_rw [h]
  let y := OrthantRayTransfer.linear c x
  change (∑ j,OrthantRayTransfer.linear c x j*lin (G j) y)=
    ∑ i,x i*(∑ j,real (ray c i) j*lin (G j) y)
  simp only [OrthantRayTransfer.linear,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vector_get,
    realVec,real,ray,Rat.cast_intCast,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem reducible_raw_terminates {m n} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cs : PolyCoeffs n) (rank : recessionRank A≤4)
    (red : ¬Irreducible (leading (coeffsToObjective cs) : Poly n ℚ)) :
    ∃ N,∀ k≥N,∃ a,CubicFourSearch.fromCoeffs A b cs k=some a := by
  cases n with
  | zero =>
    apply CubicFourSearch.fromCoeffs_complete A b cs rank
    intro c hc e
    have dim := ((cover_correct _).1 c hc).2.2.2
    rw [←recessionRank_eq_rank] at dim
    have bound : recessionRank A≤0 := (Submodule.span ℝ (recessionCone A)).finrank_le.trans_eq (by simp)
    exact (show False by omega).elim
  | succ n =>
    obtain ⟨a,G,shape,_⟩ := reducible_shape _ red
    apply CubicFourSearch.fromCoeffs_complete A b cs rank
    intro c hc e
    obtain ⟨b,H,h,sym⟩ := pullback_shape shape c
    have transport {k : ℕ} (e : k=4) (f : Objective k) (z : Row k) (P : Mat k)
        (hf : ∀ x,form f x=lin z x*bil P x x) (hs : ∀ i j,P i j=P j i) :
        CubicFourSearch.Geometry (e ▸ f) := by
      subst k; exact search_geometry hf hs
    dsimp only
    exact fun _ => transport e _ b H h sym

private theorem fuel_exists {m n} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cs : PolyCoeffs n) (rank : recessionRank A≤4)
    (red : ¬Irreducible (leading (coeffsToObjective cs) : Poly n ℚ)) :
    ∃ k,(CubicFourSearch.fromCoeffs A b cs k).isSome=true := by
  obtain ⟨N,h⟩ := reducible_raw_terminates A b cs rank red
  obtain ⟨a,ha⟩ := h N le_rfl
  exact ⟨N,by rw [ha]; rfl⟩

def solveReducible {m n} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cs : PolyCoeffs n) (rank : recessionRank A≤4)
    (red : ¬Irreducible (leading (coeffsToObjective cs) : Poly n ℚ)) :=
  let h := fuel_exists A b cs rank red
  (CubicFourSearch.fromCoeffs A b cs (Nat.find h)).get (Nat.find_spec h)

theorem solveReducible_correct {m n} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cs : PolyCoeffs n) (rank : recessionRank A≤4) (deg : ValidCubicCoeffs cs)
    (red : ¬Irreducible (leading (coeffsToObjective cs) : Poly n ℚ)) :
    match solveReducible A b cs rank red with
    | .empty => ∀ x : Point n,realPoint x∉realPolyhedron A b
    | .unbounded => ∀ B : ℝ,∃ x : Point n,realPoint x∈realPolyhedron A b ∧
        evalIntReal (coeffsToMvPolynomial cs) x<B
    | .minimum x => realPoint x∈realPolyhedron A b ∧ ∀ y : Point n,realPoint y∈realPolyhedron A b →
        evalIntReal (coeffsToMvPolynomial cs) x≤evalIntReal (coeffsToMvPolynomial cs) y := by
  let N := Nat.find (fuel_exists A b cs rank red)
  have h : CubicFourSearch.fromCoeffs A b cs N=some (solveReducible A b cs rank red) :=
    (Option.some_get _).symm
  cases e : solveReducible A b cs rank red <;> rw [e] at h <;> exact CubicFourSearch.fromCoeffs_sound A b cs N _ deg h

end CubicLinearFactor

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicLinearFactor.polar_formula,
    `CubicLinearFactor.stationary_kernel,
    `CubicLinearFactor.rational_cones,
    `CubicLinearFactor.search_geometry,
    `CubicLinearFactor.reducible_shape,
    `CubicLinearFactor.reducible_geometry,
    `CubicLinearFactor.raw_complete,
    `CubicLinearFactor.compressed_kernel,
    `CubicLinearFactor.three_forms_four,
    `CubicLinearFactor.pullback_shape,
    `CubicLinearFactor.reducible_raw_terminates,
    `CubicLinearFactor.solveReducible_correct]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
