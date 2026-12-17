import CubicSliceRowBits
import CubicRawDriftChart

namespace CubicFacetSamples
open CubicNormPolyhedron CubicPolyhedra CubicNormCertificates CubicCertificateLattice RationalProjection
open CubicSliceRowBits CubicSmallFeasibleCells OneRecessionDirection
open scoped Matrix
variable {n : ℕ}

structure Row where
  scale : ℤ
  coeff : Vec
  bound : ℤ

def Row.inequality (r : Row) : Inequality 3 := ⟨rational r.coeff,(r.bound:ℚ)⟩
def clearRow (r : Inequality 3) : Row :=
  ⟨denominator (packed r),(CubicRawDriftChart.clearRow r).1,(CubicRawDriftChart.clearRow r).2⟩
def gap {n} (r : Inequality n) (x : Fin n → ℚ) := dot r.coeff x-r.rhs
def singleRow (A : Mat) (off : Vec) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) (r : Inequality n) :=
  preRow (backward A) (-((backward A).mulVec (rational off))) (preRow (B.map (Int.castRingHom ℚ)) (rational p) r)

private theorem ra {n} (a b : Point n) : rational (a+b)=rational a+rational b := by ext i; simp [rational]
private theorem rm {n k} (B : Matrix (Fin n) (Fin k) ℤ) (y : Point k) :
    rational (B.mulVec y)=(B.map (Int.castRingHom ℚ)).mulVec (rational y) :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec B y i

theorem pre_gap {n k} (r : Inequality n) (M : Matrix (Fin n) (Fin k) ℚ) (p : Fin n → ℚ) (z : Fin k → ℚ) :
    gap (preRow M p r) z=gap r (p+M.mulVec z) := by
  change dotProduct (Matrix.vecMul r.coeff M) z-(r.rhs-dotProduct r.coeff p)=dotProduct r.coeff (p+M.mulVec z)-r.rhs
  rw [dotProduct_add,Matrix.dotProduct_mulVec]; ring

theorem single_gap (r : Inequality n) (A : Mat) (off y : Vec) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (hd : A.det≠0) : gap (singleRow A off p B r) (rational (off+A.mulVec y))=gap r (rational (p+B.mulVec y)) := by
  rw [singleRow,pre_gap,ra,Matrix.mulVec_add,neg_add_cancel_left,backward_mul A hd,pre_gap,ra,rm]

theorem clear_data (r : Inequality 3) :
    let g := clearRow r
    0<g.scale ∧ (∀ i,(g.coeff i:ℚ)=(g.scale:ℚ)*r.coeff i) ∧ (g.bound:ℚ)=(g.scale:ℚ)*r.rhs := by
  have e (i) := integral_eq (packed r) i
  refine ⟨by change (0:ℤ)<(denominator (packed r):ℤ); exact_mod_cast (Finset.prod_pos (s:=Finset.univ) (fun i _ => ((packed r i).den_pos))),?_,?_⟩
  · intro i; simpa [clearRow,homogeneousRow,packed,mul_comm] using e i.succ
  · change ((-homogeneousRow r 0:ℤ):ℚ)=_
    have k := e 0
    change (integral (packed r) 0:ℚ)=(-r.rhs)*(denominator (packed r):ℚ) at k
    push_cast; change -((integral (packed r) 0):ℚ)=(denominator (packed r):ℚ)*r.rhs
    linear_combination -k

theorem clear_gap (r : Inequality 3) (x : Fin 3 → ℚ) :
    gap (clearRow r).inequality x=((clearRow r).scale:ℚ)*gap r x := by
  obtain ⟨_,a,b⟩ := clear_data r
  simp only [gap,Row.inequality,dot,rational,a,b,mul_sub,Finset.mul_sum,mul_assoc]

theorem clear_size (r : Inequality 3) (s : ℕ) (small : RowSmall r s) :
    let g := clearRow r
    let W := 8*(s+1)
    |g.scale|≤(2:ℤ)^W ∧ |g.bound|≤(2:ℤ)^W ∧ ∀ i,|g.coeff i|≤(2:ℤ)^W := by
  let v := packed r
  have eu := payload_le r s small
  have le : (2:ℤ)^payload v≤(2:ℤ)^(8*(s+1)) := pow_le_pow_right₀ (by decide) eu
  have den : denominator v≤2^payload v := by
    apply (Finset.prod_le_prod' (s:=Finset.univ) (fun i _ => (Nat.lt_size_self (v i).den).le)).trans
    rw [Finset.prod_pow_eq_pow_sum]
    apply Nat.pow_le_pow_right (by decide)
    exact Finset.sum_le_sum (fun i _ => Nat.le_add_left ..)
  refine ⟨?_,?_,fun i => (cleared_height r i.succ).trans le⟩
  · change |(denominator v:ℤ)|≤_; rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact (by exact_mod_cast den : (denominator v:ℤ)≤(2:ℤ)^payload v).trans le
  · change |-homogeneousRow r 0|≤_; rw [abs_neg]; exact (cleared_height r 0).trans le

def node (i : Fin 4) : Vec := Fin.cases 0 (fun j => Pi.single j (1:ℤ)) i

theorem four_linear (r t : Inequality 3) (s : ℚ) (h : ∀ i,gap t (rational (node i))=s*gap r (rational (node i))) :
    ∀ y : Vec,gap t (rational y)=s*gap r (rational y) := by
  have e := h 0
  simp [gap,node,rational,dot] at e
  have coord (i) : t.coeff i=s*r.coeff i := by
    have k := h (Fin.succ i)
    have unit : rational (node i.succ)=Pi.single i (1:ℚ) := by
      ext j; by_cases eq : j=i <;> simp [rational,node,Pi.single_apply,eq]
    rw [unit] at k
    change dotProduct t.coeff (Pi.single i 1)-_=s*(dotProduct r.coeff (Pi.single i 1)-_) at k
    rw [dotProduct_single,dotProduct_single,mul_one,mul_one] at k
    linear_combination k+e
  intro y; simp only [gap,dot,coord,mul_assoc,←Finset.mul_sum,mul_sub]; linarith only [e]

def Matches (r : Inequality n) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (A : Mat) (off : Vec) (g : Row) :=
  0<g.scale ∧ ∀ i,gap g.inequality (rational (off+A.mulVec (node i)))=
    (g.scale:ℚ)*gap r (rational (p+B.mulVec (node i)))

theorem matches_all (r : Inequality n) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (A : Mat) (off : Vec) (g : Row) (h : Matches r p B A off g) (y : Vec) :
    gap g.inequality (rational (off+A.mulVec y))=(g.scale:ℚ)*gap r (rational (p+B.mulVec y)) := by
  have eq {k} (r : Inequality k) (base : Point k) (M : Matrix (Fin k) (Fin 3) ℤ) (y : Vec) :
      gap (preRow (M.map (Int.castRingHom ℚ)) (rational base) r) (rational y)=gap r (rational (base+M.mulVec y)) := by
    rw [pre_gap,ra,rm]
  exact (eq _ _ _ _).symm.trans <| (four_linear _ _ _ (fun i => (eq _ _ _ _).trans
    ((h.2 i).trans (congrArg ((g.scale:ℚ)*·) (eq _ _ _ _).symm))) y).trans (congrArg ((g.scale:ℚ)*·) (eq _ _ _ _))

def Strict (r : Inequality 3) (u v : ℝ) := along r.coeff u v<0 ∨ (r.coeff=0 ∧ 0≤r.rhs)

theorem clear_strict (r : Inequality 3) (u v : ℝ) (h : Strict r u v) : Strict (clearRow r).inequality u v := by
  obtain ⟨pos,eq,rhs⟩ := clear_data r
  rcases h with h|⟨h,b⟩
  · left
    have e (i) : (((clearRow r).coeff i):ℝ)=((clearRow r).scale:ℝ)*(r.coeff i:ℝ) := by exact_mod_cast eq i
    change (∑ i,((clearRow r).coeff i:ℝ)*axis u v i)<0
    simp only [e,mul_assoc,←Finset.mul_sum]; exact mul_neg_of_pos_of_neg (by exact_mod_cast pos) h
  · right; constructor
    · ext i; change ((clearRow r).coeff i:ℚ)=0; rw [eq,h]; simp
    · change (0:ℚ)≤(clearRow r).bound; rw [rhs]; exact mul_nonneg (by exact_mod_cast pos.le) b

theorem witness (r : Inequality n) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (A : Mat) (off : Vec) (md : A.det≠0) (u v : ℝ) (s : ℕ)
    (small : RowSmall (singleRow A off p B r) s) (strict : Strict (singleRow A off p B r) u v) :
    ∃ g : Row,Matches r p B A off g ∧ Strict g.inequality u v ∧
       |g.scale|≤(2:ℤ)^(8*(s+1)) ∧ |g.bound|≤(2:ℤ)^(8*(s+1)) ∧ ∀ i,|g.coeff i|≤(2:ℤ)^(8*(s+1)) := by
  let q := singleRow A off p B r
  refine ⟨clearRow q,⟨(clear_data _).1,fun i => ?_⟩,clear_strict _ _ _ strict,clear_size _ _ small⟩
  rw [clear_gap,single_gap _ _ _ _ _ _ md]

end CubicFacetSamples
