import CubicNormDecision
import CubicClearInput
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace CubicNormPolyhedron
open CubicNormCertificates CubicDenseCertificates CubicCertificateLattice CubicNormCompleteness
open CubicPrincipalStates CubicOrderBalance CubicCongruentUnit CubicNormNormalization
open CubicShortCertificates CubicPolyhedra RationalProjection

/-- A positive represented norm has arbitrarily large real embedding in the
same full integral coset. Only the order-unit pigeonhole theorem is needed. -/
theorem cofinal {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off y : Vec) (det : A.det≠0) (P : ℝ)
    (positive : 0<(orderNorm a b c).val (off+A.mulVec y)) :
    ∃ y' : Vec,(orderNorm a b c).val (off+A.mulVec y')=(orderNorm a b c).val (off+A.mulVec y) ∧
      P<realValue θ (off+A.mulVec y') := by
  let D := A.det.natAbs
  let H := a.natAbs+b.natAbs+c.natAbs
  have cap (j : ℤ) (h : j.natAbs≤H) : |j|≤(H:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  obtain ⟨e,ne,cong,lo,_⟩ := congruent_unit σ H D (Int.natAbs_pos.mpr det)
    (cap a (by dsimp [H]; omega)) (cap b (by dsimp [H]; omega)) (cap c (by dsimp [H]; omega))
  choose w hw using cong
  have ec : e=seed+(D:ℤ) • w := by
    ext i; change e i=seed i+(D:ℤ)*w i; linarith only [hw i]
  let z := fun p : Vec => off+A.mulVec p
  let G := (mult a b c e).mulVec
  have congr (p : Vec) : ∃ q : Vec,G (z p)=z q := by
    apply coset_of_residue A off _ (z p) p rfl
    intro i
    have e' : G (z p)=z p+(D:ℤ) • (mult a b c (z p)).mulVec w := by
      dsimp [G]; rw [product_comm,ec,Matrix.mulVec_add,at_seed,Matrix.mulVec_smul]
    rw [e']; apply Int.modEq_iff_dvd.mpr
    change A.det ∣ z p i+(D:ℤ)*_ - z p i
    rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left Int.dvd_natAbs_self _
  have root : θ^3=(a:ℝ)+b*θ+c*θ^2 := by rw [σ.constant,σ.linear,σ.quadratic]; ring
  let E := realValue θ e
  have seq (k : ℕ) : ∃ q,(orderNorm a b c).val (z q)=(orderNorm a b c).val (z y) ∧
      realValue θ (z q)=E^k*realValue θ (z y) := by
    induction k with
    | zero => exact ⟨y,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨p,hp,he⟩ := ih
      obtain ⟨q,hq⟩ := congr p
      refine ⟨q,?_,?_⟩
      · rw [←hq]; exact (CubicNormCompleteness.norm_mul a b c e (z p)).trans (by rw [ne,one_mul,hp])
      · rw [←hq]; dsimp [G]; rw [real_product a b c θ root,he,pow_succ]; dsimp [E]; ring
  have rp : 0<realValue θ (z y) := by
    have h : (0:ℝ)<(orderNorm a b c).val (z y) := by exact_mod_cast positive
    rw [norm_formula σ] at h
    exact pos_of_mul_pos_left h (add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (P/realValue θ (z y)) (by dsimp [E]; linarith : 1<E)
  obtain ⟨q,hq,eq⟩ := seq k
  exact ⟨q,hq,eq ▸ (div_lt_iff₀ rp).mp hk⟩

def axis (u v : ℝ) : Fin 3 → ℝ := ![u^2+v^2,-2*u,1]

def along (h : Fin 3 → ℚ) (u v : ℝ) := ∑ i,(h i:ℝ)*axis u v i

/-- In the irreducible power basis, a rational row parallel to the real axis
must have zero linear part. This handles constant constraints on a slice. -/
theorem axis_independent {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (h : Fin 3 → ℚ) (eq : along h u v=0) : h=0 := by
  let g := OneRecessionDirection.integral h
  let w : Vec := ![g 2-c*g 1-b*g 0,g 1-c*g 0,g 0]
  have hscale (i) : (g i:ℝ)=(OneRecessionDirection.denominator h:ℝ)*(h i:ℝ) := by
    rw [mul_comm]; exact_mod_cast OneRecessionDirection.integral_eq h i
  have z : (g 0:ℝ)*(u^2+v^2)+(g 1:ℝ)*(-2*u)+(g 2:ℝ)=0 := by
    simp [along,axis,Fin.sum_univ_three] at eq
    rw [hscale,hscale,hscale]; linear_combination (OneRecessionDirection.denominator h:ℝ)*eq
  have hw := σ.independent w (by
    simp [w,realValue,σ.linear,σ.quadratic]; linear_combination z)
  have zero (i) : g i=0 := by
    have h0 := congrFun hw 2
    have h1 := congrFun hw 1
    have h2 := congrFun hw 0
    simp [w] at h0 h1 h2
    fin_cases i <;> simp_all
  ext i
  by_contra h'
  exact OneRecessionDirection.integral_ne h' (zero i)

theorem decompose_row (h : Fin 3 → ℚ) (θ u v : ℝ) (hv : 0<v) :
    ∃ s l m : ℝ,s*((θ-u)^2+v^2)=along h u v ∧ ∀ z : Vec,
      (dot h (rational z):ℝ)=s*realValue θ z+l*CubicNormNormalization.realPart u v z+m*CubicNormNormalization.imagPart u v z := by
  let D := (θ-u)^2+v^2
  have pd : 0<D := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  let s := along h u v / D
  let l := (h 0:ℝ)-s
  let m := ((h 1:ℝ)-s*θ-l*u)/v
  have e : s*D=along h u v := div_mul_cancel₀ _ pd.ne'
  refine ⟨s,l,m,e,?_⟩
  intro z
  have im : m*v=(h 1:ℝ)-s*θ-l*u := div_mul_cancel₀ _ hv.ne'
  simp [along,axis,Fin.sum_univ_three,D] at e
  simp only [dot,Fin.sum_univ_three,rational,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,realValue,CubicNormNormalization.realPart,CubicNormNormalization.imagPart]
  dsimp [l] at im ⊢; linear_combination -(z 2:ℝ)*e - ((z 1:ℝ)+2*u*z 2)*im

/-- The positive axis lies strictly inside every nonconstant inequality. -/
def Faces (P : List (Inequality 3)) (u v : ℝ) :=
  ∀ r∈P, along r.coeff u v<0 ∨ (r.coeff=0 ∧ 0≤r.rhs)

/-- The real-axis coefficient of a rational row can be tested using one
integral ternary norm. The nonreal conjugate factors have positive product. -/
def normalElement (b c : ℤ) (h : Fin 3 → ℚ) : Vec :=
  let g := OneRecessionDirection.integral h
  ![g 2-c*g 1-b*g 0,g 1-c*g 0,g 0]

theorem normal_observation {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (h : Fin 3 → ℚ) :
    realValue θ (normalElement b c h)=(OneRecessionDirection.denominator h:ℝ)*along h u v := by
  have scale (i) : (OneRecessionDirection.integral h i:ℝ)=(OneRecessionDirection.denominator h:ℝ)*(h i:ℝ) := by
    rw [mul_comm]; exact_mod_cast OneRecessionDirection.integral_eq h i
  simp [normalElement,realValue,scale,along,axis,Fin.sum_univ_three,σ.linear,σ.quadratic]; ring

theorem norm_negative {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (z : Vec) :
    (orderNorm a b c).val z<0 ↔ realValue θ z<0 := by
  by_cases nz : z=0
  · subst z; simp [realValue,orderNorm_val,mult,columns,Matrix.det_fin_three]
  let w := CubicMinkowskiBalance.coords (powerBasis θ u v σ.pos) z
  have pos : 0<CubicMinkowskiBalance.imagSq w := by
    have h := norm_lower σ z nz
    change 1≤|w 0| * CubicMinkowskiBalance.imagSq w at h
    exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (abs_nonneg _)
  have tr : (orderNorm a b c).val z<0 ↔ (((orderNorm a b c).val z):ℝ)<0 := by exact_mod_cast Iff.rfl
  rw [tr,norm_formula σ]
  exact ⟨fun h => neg_of_mul_neg_left h pos.le,fun h => mul_neg_of_neg_of_pos h pos⟩

def rowTest (a b c : ℤ) (r : Inequality 3) : Bool :=
  decide ((orderNorm a b c).val (normalElement b c r.coeff)<0 ∨ (r.coeff=0 ∧ 0≤r.rhs))

theorem test_faces {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (P : List (Inequality 3)) :
    P.all (rowTest a b c)=true ↔ Faces P u v := by
  have eq (h : Fin 3 → ℚ) : (orderNorm a b c).val (normalElement b c h)<0 ↔ along h u v<0 := by
    rw [norm_negative σ,normal_observation σ]
    have dp : 0<OneRecessionDirection.denominator h :=
      Finset.prod_pos (fun i _ => (h i).den_pos)
    have dpr : (0:ℝ)<OneRecessionDirection.denominator h := by exact_mod_cast dp
    exact ⟨fun e => neg_of_mul_neg_right e dpr.le,fun e => mul_neg_of_pos_of_neg dpr e⟩
  simp [Faces,rowTest,eq]

theorem at_height {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (P : List (Inequality 3)) (T : ℤ) (hp : Faces P u v) :
    ∃ R : ℝ,∀ z : Vec,(orderNorm a b c).val z≤T → R<realValue θ z → inPoly P (rational z) := by
  induction P with
  | nil => exact ⟨0,fun _ _ _ r hr => (List.not_mem_nil hr).elim⟩
  | cons r rs ih =>
    obtain ⟨R,hr⟩ := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    rcases hp r List.mem_cons_self with h|⟨h,k⟩
    · obtain ⟨s,l,m,e,eq⟩ := decompose_row r.coeff θ u v σ.pos
      have pd : 0<(θ-u)^2+v^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos σ.pos)
      have sn : s<0 := neg_of_mul_neg_left (e.trans_lt h) pd.le
      let B := (|(r.rhs:ℝ)|+|l|+|m|+1)/(-s)
      refine ⟨max R (max (max 1 (T:ℝ)) B),fun z hz hh => ?_⟩
      have hi := (max_lt_iff.mp hh).2
      have rv : max 1 (T:ℝ)<realValue θ z := (max_lt_iff.mp hi).1
      have tr := (max_lt_iff.mp rv).2
      have rr := (max_lt_iff.mp rv).1
      have bound := (div_lt_iff₀ (neg_pos.mpr sn)).mp ((max_lt_iff.mp hi).2)
      have id : ((orderNorm a b c).val z:ℝ)=realValue θ z*(CubicNormNormalization.realPart u v z^2+CubicNormNormalization.imagPart u v z^2) := by
        rw [norm_formula σ,coordinate]; rfl
      have le : CubicNormNormalization.realPart u v z^2+CubicNormNormalization.imagPart u v z^2≤1 := by
        have ht : ((orderNorm a b c).val z:ℝ)≤T := by exact_mod_cast hz
        by_contra! bad
        nlinarith only [ht,tr,id,mul_pos (by linarith only [rr] : 0<realValue θ z) (sub_pos.mpr bad)]
      have ol (x y : ℝ) (b : x^2+y^2≤1) : |x|≤1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg y,sq_nonneg (x+1),sq_nonneg (x-1)]
      have term (k x : ℝ) (hx : |x|≤1) : k*x≤|k| := (le_abs_self _).trans ((abs_mul k x) ▸ (by simpa using mul_le_mul_of_nonneg_left hx (abs_nonneg k)))
      intro row hm
      rcases List.mem_cons.mp hm with rfl|hm
      · apply (Rat.cast_le (K:=ℝ)).mp
        rw [eq]
        linarith only [bound,term l _ (ol _ _ le),term m _ (ol (CubicNormNormalization.imagPart u v z) (CubicNormNormalization.realPart u v z) (by linarith only [le])),neg_abs_le (row.rhs:ℝ)]
      · exact hr z hz (max_lt_iff.mp hh).1 row hm
    · refine ⟨R,fun z hz hh row hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl|hm
      · simpa [h,dot] using k
      · exact hr z hz hh row hm

theorem return_to_polyhedron {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off y : Vec) (det : A.det≠0) (P : List (Inequality 3)) (hp : Faces P u v)
    (pos : 0<(orderNorm a b c).val (off+A.mulVec y)) :
    ∃ y' : Vec,(orderNorm a b c).val (off+A.mulVec y')=(orderNorm a b c).val (off+A.mulVec y) ∧
      inPoly P (rational (off+A.mulVec y')) := by
  obtain ⟨R,hr⟩ := at_height σ P ((orderNorm a b c).val (off+A.mulVec y)) hp
  obtain ⟨y',he,hh⟩ := cofinal σ A off y det R pos
  exact ⟨y',he,hr _ he.le hh⟩

theorem restricted_exact {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off : Vec) (det : A.det≠0) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (hA : CubicIdealHeights.SmallMat ((2:ℤ)^S) A) (ho : CubicIdealHeights.Small ((2:ℤ)^S) off)
    (T : ℤ) (ht : T≤(2:ℤ)^S) (P : List (Inequality 3)) (hp : Faces P u v) :
    boundedTest a b c A off T S=true ↔ ∃ y : Vec,
      inPoly P (rational (off+A.mulVec y)) ∧
      0<(orderNorm a b c).val (off+A.mulVec y) ∧ (orderNorm a b c).val (off+A.mulVec y)≤T := by
  rw [CubicShortCertificates.exact σ A off det S ha hb hc hA ho T ht]
  constructor
  · rintro ⟨y,hp',hh⟩
    obtain ⟨y',eq,inside⟩ := return_to_polyhedron σ A off y det P hp hp'
    exact ⟨y',inside,eq ▸ hp',eq ▸ hh⟩
  · rintro ⟨y,_,hz,hh⟩; exact ⟨y,hz,hh⟩
/-- Acceptance from rational inequalities and integer order data is sound for the
restricted threshold. The same test is complete when the rows admit the axis. -/
def check (a b c : ℤ) (A : Mat) (off : Vec) (S : ℕ) (T : ℤ) (P : List (Inequality 3)) :=
  P.all (rowTest a b c) && boundedTest a b c A off T S

theorem check_exact {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off : Vec) (det : A.det≠0) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (hA : CubicIdealHeights.SmallMat ((2:ℤ)^S) A) (ho : CubicIdealHeights.Small ((2:ℤ)^S) off)
    (T : ℤ) (ht : T≤(2:ℤ)^S) (P : List (Inequality 3)) :
    check a b c A off S T P=true ↔ Faces P u v ∧ ∃ y : Vec,
      inPoly P (rational (off+A.mulVec y)) ∧
      0<(orderNorm a b c).val (off+A.mulVec y) ∧ (orderNorm a b c).val (off+A.mulVec y)≤T := by
  rw [check,Bool.and_eq_true,test_faces σ]
  exact and_congr_right (fun h => restricted_exact σ A off det S ha hb hc hA ho T ht P h)
/-- Pull an ambient row back through an affine rational map. -/
def preRow {n m} (B : Matrix (Fin n) (Fin m) ℚ) (p : Fin n → ℚ) (r : Inequality n) : Inequality m :=
  ⟨Matrix.vecMul r.coeff B,r.rhs-dot r.coeff p⟩

theorem preRows {n m} (B : Matrix (Fin n) (Fin m) ℚ) (p : Fin n → ℚ)
    (P : List (Inequality n)) (z : Fin m → ℚ) :
    inPoly (P.map (preRow B p)) z ↔ inPoly P (p+B.mulVec z) := by
  have one (r : Inequality n) : dot (preRow B p r).coeff z≤(preRow B p r).rhs ↔
      dot r.coeff (p+B.mulVec z)≤r.rhs := by
    change dotProduct (Matrix.vecMul r.coeff B) z≤r.rhs-dotProduct r.coeff p ↔ _
    change _ ↔ dotProduct r.coeff (p+B.mulVec z)≤r.rhs
    rw [dotProduct_add,Matrix.dotProduct_mulVec]; constructor <;> intro h <;> linarith
  simp [inPoly,List.mem_map,one]

/-- Recover lattice parameters from power coordinates using signed Cramer
inversion. Matrix dimension here is always three. -/
def backward (A : Mat) : Matrix (Fin 3) (Fin 3) ℚ :=
  (A.det:ℚ)⁻¹ • A.adjugate.map (Int.castRingHom ℚ)

theorem backward_mul (A : Mat) (det : A.det≠0) (y : Vec) :
    (backward A).mulVec (rational (A.mulVec y))=rational y := by
  have p : (A.det:ℚ)≠0 := by exact_mod_cast det
  have eq : A.adjugate.mulVec (A.mulVec y)=A.det • y := by
    rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  rw [backward,Matrix.smul_mulVec_assoc]; ext i
  have mo := (Int.castRingHom ℚ).map_mulVec A.adjugate (A.mulVec y) i
  change (A.det:ℚ)⁻¹ * ((A.adjugate.map (Int.castRingHom ℚ)).mulVec (rational (A.mulVec y)) i)=(y i:ℚ)
  change ((A.adjugate.mulVec (A.mulVec y) i:ℤ):ℚ)=((A.adjugate.map (Int.castRingHom ℚ)).mulVec (rational (A.mulVec y)) i) at mo
  rw [←mo,eq]; change (A.det:ℚ)⁻¹*((A.det*y i:ℤ):ℚ)=(y i:ℚ)
  rw [Int.cast_mul,←mul_assoc,inv_mul_cancel₀ p,one_mul]

/-- The user-supplied polyhedron has the original ambient dimension. A point
of its integer slice is p+B y, and the field element has coordinates off+A y. -/
def sliceRows {n} (A : Mat) (off : Vec) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (P : List (Inequality n)) :=
  (P.map (preRow (B.map (Int.castRingHom ℚ)) (rational p))).map
    (preRow (backward A) (-((backward A).mulVec (rational off))))

theorem slice_spec {n} (A : Mat) (off : Vec) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (P : List (Inequality n)) (det : A.det≠0) (y : Vec) :
    inPoly (sliceRows A off p B P) (rational (off+A.mulVec y)) ↔
      inPoly P (rational (p+B.mulVec y)) := by
  have add {k} (x z : Point k) : rational (x+z)=rational x+rational z := by ext i; simp [rational]
  rw [sliceRows,preRows,add,Matrix.mulVec_add,neg_add_cancel_left,backward_mul A det,preRows,add]
  have eq : (B.map (Int.castRingHom ℚ)).mulVec (rational y)=rational (B.mulVec y) :=
    funext fun i => ((Int.castRingHom ℚ).map_mulVec B y i).symm
  rw [eq]

theorem original_slice {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off : Vec) (det : A.det≠0) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (hA : CubicIdealHeights.SmallMat ((2:ℤ)^S) A) (ho : CubicIdealHeights.Small ((2:ℤ)^S) off)
    (T : ℤ) (ht : T≤(2:ℤ)^S) {n} (P : List (Inequality n))
    (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) :
    let rows := sliceRows A off p B P
    check a b c A off S T rows=true ↔ Faces rows u v ∧ ∃ y : Vec,
      inPoly P (rational (p+B.mulVec y)) ∧
      0<(orderNorm a b c).val (off+A.mulVec y) ∧ (orderNorm a b c).val (off+A.mulVec y)≤T := by
  dsimp only
  rw [check_exact σ A off det S ha hb hc hA ho T ht]
  simp_rw [slice_spec A off p B P det]

open CubicBalancedGenerators CubicDenseEncoding
abbrev Word (S : ℕ) := CubicCertificateLayout.Fields (steps S) (fieldWidth S)

def wordTest (a b c : ℤ) (A : Mat) (off : Vec) (T : ℤ) (S : ℕ)
    (P : List (Inequality 3)) (w : Word S) : Bool :=
  P.all (rowTest a b c) && test a b c A off T (read ((CubicCertificateLayout.fieldsEquiv _ _).symm w))

theorem word_exists (a b c : ℤ) (A : Mat) (off : Vec) (T : ℤ) (S : ℕ)
    (P : List (Inequality 3)) :
    (∃ w : Word S,wordTest a b c A off T S P w=true) ↔ check a b c A off S T P=true := by
  simp only [wordTest,check,Bool.and_eq_true,boundedTest,decide_eq_true_eq]
  exact exists_and_left

def affineExpr (p : ℤ) (row : Vec) : Expr :=
  .add (.c p) (.add (.mul (.c (row 0)) (.var 0))
    (.add (.mul (.c (row 1)) (.var 1)) (.mul (.c (row 2)) (.var 2))))

theorem affine_val (p : ℤ) (r x : Vec) :
    (affineExpr p r).val x=p+dotProduct r x := by simp [affineExpr,Expr.val,dotProduct,Fin.sum_univ_three]; ring

def monExpr {n} (g : Fin n → Expr) : Monomial n → Expr
  | .constant => .c 1
  | .linear i => g i
  | .quadratic i j => .mul (g i) (g j)
  | .cubic i j k => .mul (.mul (g i) (g j)) (g k)

def pullExpr {n} (g : Fin n → Expr) : CubicIntegerJets.Input n → Expr
  | [] => .c 0
  | t::ts => .add (.mul (.c t.1) (monExpr g t.2)) (pullExpr g ts)

theorem pull_val {n} (g : Fin n → Expr) (f : CubicIntegerJets.Input n) (y : Vec) :
    (pullExpr g f).val y=CubicIntegerJets.evalZ f (fun i => (g i).val y) := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    have e : (monExpr g t.2).val y=CubicIntegerJets.mon (fun i => (g i).val y) t.2 := by cases t.2 <;> rfl
    change t.1*(monExpr g t.2).val y+(pullExpr g ts).val y=_
    rw [e,ih]; rfl

/-- Compare the actual pulled-back objective with a positive rational multiple
of the norm plus a rational constant after clearing all denominators. -/
def identityTest {n} (f : Objective n) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (a b c : ℤ) (A : Mat) (off : Vec) (d gain bias : ℤ) : Bool :=
  Expr.equal (.mul (.c d) (pullExpr (fun i => affineExpr (p i) (B i)) (CubicClearInput.clear f)))
    (.add (.mul (.c gain) ((orderNorm a b c).sub (fun i => affineExpr (off i) (A i)))) (.c bias))

theorem identity_sound {n} (f : Objective n) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (a b c : ℤ) (A : Mat) (off : Vec) (d gain bias : ℤ) (pass : identityTest f p B a b c A off d gain bias=true) (y : Vec) :
    (d:ℚ)*CubicClearInput.denom f*evaluate f (p+B.mulVec y) =
      (gain:ℚ)*((orderNorm a b c).val (off+A.mulVec y):ℚ)+bias := by
  have pol := Expr.equal_sound pass y
  change d*(pullExpr _ _).val y=gain*((orderNorm a b c).sub _).val y+bias at pol
  simp only [pull_val,Expr.val_sub,affine_val] at pol
  have e : d*CubicIntegerJets.evalZ (CubicClearInput.clear f) (p+B.mulVec y)=
      gain*(orderNorm a b c).val (off+A.mulVec y)+bias := pol
  have ec := congrArg (fun x : ℤ => (x:ℚ)) e
  push_cast at ec
  rw [CubicIntegerJets.correct_eval,CubicClearInput.evaluate_clear] at ec
  simpa only [mul_assoc] using ec

/-- A single packed witness is tested directly on the ambient constraints and
the original sparse rational objective. Its soundness does not require the
integer minimizer or the return exponent to be written in the certificate. -/
def ambientTest {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ)
    (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) (a b c : ℤ) (A : Mat) (off : Vec)
    (d gain bias T : ℤ) (S : ℕ) (w : Word S) : Bool :=
  decide (0<d ∧ 0≤gain ∧ (gain:ℚ)*T+bias≤(d:ℚ)*CubicClearInput.denom f*t) &&
  identityTest f p B a b c A off d gain bias &&
  wordTest a b c A off T S (sliceRows A off p B P) w

theorem ambient_sound {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ)
    (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) {a b c : ℤ} {θ u v : ℝ}
    (σ : Signature a b c θ u v) (A : Mat) (off : Vec) (det : A.det≠0)
    (d gain bias T : ℤ) (S : ℕ) (w : Word S)
    (ok : ambientTest P f t p B a b c A off d gain bias T S w=true) :
    ∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t := by
  simp only [ambientTest,wordTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨dp,gn,hh⟩,id⟩,geom,word⟩ := ok
  obtain ⟨y,hy,hle⟩ := CubicCertificateLattice.verify_sound (norm:=orderNorm a b c) (A:=A) (c:=off) (T:=T) word
  obtain ⟨y',eq,inside⟩ := return_to_polyhedron σ A off y det _ ((test_faces σ _).mp geom) hy
  have fval := identity_sound f p B a b c A off d gain bias id y'
  have hb : (gain:ℚ)*((orderNorm a b c).val (off+A.mulVec y'):ℚ)+bias≤(gain:ℚ)*T+bias :=
    by exact_mod_cast add_le_add_right (mul_le_mul_of_nonneg_left (eq.trans_le hle) gn) bias
  have D : (0:ℚ)<(d:ℚ)*CubicClearInput.denom f :=
    mul_pos (by exact_mod_cast dp) (by exact_mod_cast CubicClearInput.denominator_pos f)
  exact ⟨_,(slice_spec A off p B P det y').mp inside,le_of_mul_le_mul_left (fval.le.trans (hb.trans hh)) D⟩

def evalOrder (a b c k : ℤ) := k^3-(a+b*k+c*k^2)

def fieldTest (a b c k : ℤ) : Bool :=
  decide (CubicRawNorm.discr a b c<0 ∧ evalOrder a b c k<0 ∧ 0<evalOrder a b c (k+1))

open Polynomial CubicIrreducibleOrder in
theorem field_sound (a b c k : ℤ) (pass : fieldTest a b c k=true) :
    ∃ θ u v : ℝ,Signature a b c θ u v := by
  obtain ⟨hd,hk,hn⟩ := of_decide_eq_true pass
  apply CubicRawNorm.signature a b c _ hd
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have d : (defining a b c).natDegree=3 := by unfold defining; compute_degree!
    rw [d]; decide
  intro q hq
  let p : ℤ[X] := X^3-(C c*X^2+C b*X+C a)
  have monic : p.Monic := by dsimp [p]; monicity!
  have rel : q^3=((a:ℚ)+b*q+c*q^2) := by
    simp [IsRoot,defining] at hq; linarith
  have qe : aeval q p=0 := by simp [p]; linarith only [rel]
  obtain ⟨j,hj⟩ := isInteger_of_is_root_of_monic monic qe
  change (j:ℚ)=q at hj
  rw [←hj] at rel
  let t : ℝ := j
  have root : t^3=(a:ℝ)+b*t+c*t^2 := by dsimp [t]; exact_mod_cast rel
  let u := ((c:ℝ)-t)/2
  let g := -(b:ℝ)-2*t*u-u^2
  have cc : (c:ℝ)=t+2*u := by dsimp [u]; ring
  have bb : (b:ℝ)= -(2*t*u+u^2+g) := by dsimp [g]; ring
  have aa : (a:ℝ)=t*(u^2+g) := by rw [bb,cc] at root; linarith only [root]
  have disc : (CubicRawNorm.discr a b c:ℝ)= -4*g*((t-u)^2+g)^2 := by
    unfold CubicRawNorm.discr; push_cast; rw [aa,bb,cc]; ring
  have dn : (CubicRawNorm.discr a b c:ℝ)<0 := by exact_mod_cast hd
  have gp : 0<g := by
    by_contra! neg; rw [disc] at dn
    exact (not_lt_of_ge (mul_nonneg (by linarith : 0≤ -4*g) (sq_nonneg _))) dn
  have factor (w : ℤ) : (evalOrder a b c w:ℝ)=((w:ℝ)-t)*(((w:ℝ)-u)^2+g) := by
    unfold evalOrder; push_cast; rw [aa,bb,cc]; ring
  have left : (evalOrder a b c k:ℝ)<0 := by exact_mod_cast hk
  have right : (0:ℝ)< evalOrder a b c (k+1) := by exact_mod_cast hn
  rw [factor] at left right
  have l := neg_of_mul_neg_left left (add_nonneg (sq_nonneg _) gp.le)
  have r := pos_of_mul_pos_left right (add_nonneg (sq_nonneg _) gp.le)
  have l' : k<j := by exact_mod_cast (sub_neg.mp l : (k:ℝ)<j)
  have r' : j<k+1 := by exact_mod_cast (sub_pos.mp r : (j:ℝ)<((k+1:ℤ):ℝ))
  omega

theorem field_complete {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S) :
    ∃ k : ℤ,|k|≤4*(2:ℤ)^S+1 ∧ fieldTest a b c k=true := by
  let k := ⌊θ⌋
  have up := Int.lt_floor_add_one θ
  have lo := Int.floor_le θ
  have ne : (k:ℝ)≠θ := by
    intro h
    have zero := σ.independent ![-k,1,0] (by simp [realValue,h])
    have bad := congrFun zero 1
    simp at bad
  have gap : (k:ℝ)<θ := lt_of_le_of_ne lo ne
  have de : (CubicRawNorm.discr a b c:ℝ)= -4*v^2*((θ-u)^2+v^2)^2 := by
    unfold CubicRawNorm.discr; push_cast; rw [σ.constant,σ.linear,σ.quadratic]; ring
  have vn := sq_pos_of_pos σ.pos
  have dn : (CubicRawNorm.discr a b c:ℝ)<0 := by
    rw [de]; exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) vn))
  have factor (w : ℤ) : (evalOrder a b c w:ℝ)=((w:ℝ)-θ)*(((w:ℝ)-u)^2+v^2) := by
    unfold evalOrder; push_cast; rw [σ.constant,σ.linear,σ.quadratic]; ring
  have lower : (evalOrder a b c k:ℝ)<0 := by
    rw [factor]; exact mul_neg_of_neg_of_pos (sub_neg.mpr gap) (add_pos_of_nonneg_of_pos (sq_nonneg _) vn)
  have higher : (0:ℝ)<evalOrder a b c (k+1) := by
    rw [factor]; exact mul_pos (sub_pos.mpr (by exact_mod_cast up)) (add_pos_of_nonneg_of_pos (sq_nonneg _) vn)
  have size := (root_sizes σ ((2:ℝ)^S) (one_le_pow₀ (by norm_num))
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc)).1
  exact ⟨k,by exact_mod_cast (show |(k:ℝ)|≤4*(2:ℝ)^S+1 by rw [abs_le]; constructor <;> linarith [(abs_le.mp size).1,(abs_le.mp size).2]),
    decide_eq_true ⟨by exact_mod_cast dn,by exact_mod_cast lower,by exact_mod_cast higher⟩⟩

/-- No geometric, irreducibility or lattice promises are made to the checker. -/
def rawTest {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ)
    (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) (a b c k : ℤ) (A : Mat) (off : Vec)
    (d gain bias T : ℤ) (S : ℕ) (w : Word S) : Bool :=
  fieldTest a b c k && decide (A.det≠0) && ambientTest P f t p B a b c A off d gain bias T S w

theorem raw_sound {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ)
    (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) (a b c k : ℤ) (A : Mat) (off : Vec)
    (d gain bias T : ℤ) (S : ℕ) (w : Word S)
    (ok : rawTest P f t p B a b c k A off d gain bias T S w=true) :
    ∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t := by
  simp only [rawTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,sig⟩ := field_sound a b c k ok.1.1
  exact ambient_sound P f t p B sig A off ok.1.2 d gain bias T S w ok.2

private noncomputable def powers (k : Key) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![k.1,k.2.1,k.2.2]

private theorem powers_injective : Function.Injective powers := by
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩ e
  have h := Finsupp.equivFunOnFinite.symm.injective e
  have p := congrFun h 0
  have q := congrFun h 1
  have r := congrFun h 2
  simp_all

private noncomputable def asPolynomial : Terms → MvPolynomial (Fin 3) ℤ
  | [] => 0
  | (k,a)::ts => MvPolynomial.monomial (powers k) a+asPolynomial ts

private theorem polynomial_coeff (ts : Terms) (k : Key) :
    MvPolynomial.coeff (powers k) (asPolynomial ts)=CubicNormCertificates.coeff ts k := by
  induction ts with
  | nil => simp [asPolynomial,CubicNormCertificates.coeff]
  | cons t ts ih =>
    obtain ⟨j,b⟩ := t
    simp [asPolynomial,CubicNormCertificates.coeff,ih,powers_injective.eq_iff]

private theorem polynomial_eval (ts : Terms) (y : Vec) :
    MvPolynomial.eval y (asPolynomial ts)=total ts y := by
  induction ts with
  | nil => simp [asPolynomial,total]
  | cons t ts ih =>
    obtain ⟨j,b⟩ := t
    simp only [asPolynomial,map_add,MvPolynomial.eval_monomial,ih]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [powers,mon,total,Fin.prod_univ_three,mul_assoc]

/-- The finite coefficient comparison also recognizes every true polynomial
identity in three integral parameters. -/
theorem expression_exact (p q : Expr) :
    p.equal q=true ↔ ∀ y : Vec,p.val y=q.val y := by
  refine ⟨Expr.equal_sound,fun h => ?_⟩
  have eq : asPolynomial p.expand=asPolynomial q.expand := MvPolynomial.funext fun y => by
    simp only [polynomial_eval,Expr.expand_ok,h]
  apply decide_eq_true
  intro k _
  rw [←polynomial_coeff,←polynomial_coeff,eq]

theorem identity_complete {n} (f : Objective n) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (a b c : ℤ) (A : Mat) (off : Vec) (d gain bias : ℤ)
    (h : ∀ y : Vec,(d:ℚ)*CubicClearInput.denom f*evaluate f (p+B.mulVec y)=
      (gain:ℚ)*((orderNorm a b c).val (off+A.mulVec y):ℚ)+bias) :
    identityTest f p B a b c A off d gain bias=true := by
  apply (expression_exact ..).mpr; intro y
  change d*(pullExpr _ _).val y=gain*((orderNorm a b c).sub _).val y+bias
  simp only [pull_val,Expr.val_sub,affine_val]
  change d*CubicIntegerJets.evalZ (CubicClearInput.clear f) (p+B.mulVec y)=
      gain*(orderNorm a b c).val (off+A.mulVec y)+bias
  apply (Int.cast_injective (α:=ℚ))
  simp only [Int.cast_mul,Int.cast_add,CubicIntegerJets.correct_eval,CubicClearInput.evaluate_clear]
  simpa only [mul_assoc] using h y

/-- Every soluble recognized positive-norm slice has a packed certificate back
on the original rational inequalities and objective. The exponent of a
returning unit is absent from the witness. -/
theorem raw_complete_on_slice {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ)
    (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) {a b c : ℤ} {θ u v : ℝ}
    (σ : Signature a b c θ u v) (A : Mat) (off : Vec) (det : A.det≠0)
    (d gain bias T : ℤ) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (hA : CubicIdealHeights.SmallMat ((2:ℤ)^S) A) (ho : CubicIdealHeights.Small ((2:ℤ)^S) off)
    (ht : T≤(2:ℤ)^S) (dp : 0<d) (gn : 0≤gain)
    (level : (gain:ℚ)*T+bias≤(d:ℚ)*CubicClearInput.denom f*t)
    (identity : ∀ y : Vec,(d:ℚ)*CubicClearInput.denom f*evaluate f (p+B.mulVec y)=
      (gain:ℚ)*((orderNorm a b c).val (off+A.mulVec y):ℚ)+bias)
    (faces : Faces (sliceRows A off p B P) u v)
    (sol : ∃ y : Vec,0<(orderNorm a b c).val (off+A.mulVec y) ∧ (orderNorm a b c).val (off+A.mulVec y)≤T) :
    ∃ k : ℤ,|k|≤4*(2:ℤ)^S+1 ∧ ∃ w : Word S,rawTest P f t p B a b c k A off d gain bias T S w=true := by
  obtain ⟨k,kb,ok⟩ := field_complete σ S ha hb hc
  have id := identity_complete f p B a b c A off d gain bias identity
  have bound := (CubicShortCertificates.exact σ A off det S ha hb hc hA ho T ht).mpr sol
  obtain ⟨w,hw⟩ := (word_exists a b c A off T S (sliceRows A off p B P)).mpr
    (by simp only [check,Bool.and_eq_true]; exact ⟨(test_faces σ _).mpr faces,bound⟩)
  exact ⟨k,kb,w,by simp [rawTest,ambientTest,ok,det,dp,gn,level,id,hw]⟩

end CubicNormPolyhedron

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicNormPolyhedron.cofinal,
    `CubicNormPolyhedron.axis_independent,
    `CubicNormPolyhedron.decompose_row,
    `CubicNormPolyhedron.normal_observation,
    `CubicNormPolyhedron.norm_negative,
    `CubicNormPolyhedron.test_faces,
    `CubicNormPolyhedron.at_height,
    `CubicNormPolyhedron.return_to_polyhedron,
    `CubicNormPolyhedron.restricted_exact,
    `CubicNormPolyhedron.check_exact,
    `CubicNormPolyhedron.preRows,
    `CubicNormPolyhedron.backward_mul,
    `CubicNormPolyhedron.slice_spec,
    `CubicNormPolyhedron.original_slice,
    `CubicNormPolyhedron.word_exists,
    `CubicNormPolyhedron.affine_val,
    `CubicNormPolyhedron.pull_val,
    `CubicNormPolyhedron.identity_sound,
    `CubicNormPolyhedron.ambient_sound,
    `CubicNormPolyhedron.field_sound,
    `CubicNormPolyhedron.field_complete,
    `CubicNormPolyhedron.raw_sound,
    `CubicNormPolyhedron.expression_exact,
    `CubicNormPolyhedron.identity_complete,
    `CubicNormPolyhedron.raw_complete_on_slice]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
