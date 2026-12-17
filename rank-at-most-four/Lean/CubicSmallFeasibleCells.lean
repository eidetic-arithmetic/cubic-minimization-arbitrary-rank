import CubicMinorCones
import CubicCellBitBounds

namespace CubicSmallFeasibleCells
open CubicPolyhedra CubicMinorVertices IntegerMonoidCover OneRecessionDirection
open RationalProjection CubicOrthantReduction
variable {n : ℕ}

def packed (r : Inequality n) : Fin (n+1) → ℚ := Fin.cons (-r.rhs) r.coeff
def homogeneousRow (r : Inequality n) := integral (packed r)
def payload (z : Fin (n+1) → ℚ) := ∑ i,((z i).num.natAbs.size+(z i).den.size)
def rowBudget (A : List (Inequality n)) := (A.map (fun r => payload (packed r))).sum

theorem cleared_height (r : Inequality n) (i : Fin (n+1)) :
    |homogeneousRow r i|≤(2:ℤ)^payload (packed r) := by
  let z := packed r
  have prod : ∏ j∈Finset.univ.erase i,(z j).den ≤ ∏ j∈Finset.univ.erase i,2^((z j).den.size) :=
    Finset.prod_le_prod' (fun j _ => (Nat.lt_size_self _).le)
  have ex : (z i).num.natAbs*(∏ j∈Finset.univ.erase i,(z j).den)≤2^payload z := by
    apply (Nat.mul_le_mul (Nat.lt_size_self _).le prod).trans
    rw [Finset.prod_pow_eq_pow_sum,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have a := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => (z j).num.natAbs.size) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have b := Finset.sum_le_sum_of_subset (Finset.erase_subset i (Finset.univ : Finset (Fin (n+1)))) (f:=fun j => (z j).den.size)
    unfold payload; rw [Finset.sum_add_distrib]; exact Nat.add_le_add a b
  change |(z i).num*(↑(∏ j∈Finset.univ.erase i,(z j).den):ℤ)|≤_
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),←Int.natCast_natAbs]
  exact_mod_cast ex

theorem homogeneous_value (r : Inequality n) (y : V (n+1)) :
    value (homogeneousRow r) y=(denominator (packed r):ℝ)*
      ((∑ i,(r.coeff i:ℝ)*y i.succ)-(r.rhs:ℝ)*y 0) := by
  have cast (j) : (homogeneousRow r j:ℝ)=((packed r j:ℚ):ℝ)*(denominator (packed r):ℝ) := by
    exact_mod_cast integral_eq (packed r) j
  simp only [value,cast,Fin.sum_univ_succ,packed,Fin.cons_zero,Fin.cons_succ,Rat.cast_neg,Finset.mul_sum,mul_sub]
  have comm (i : Fin n) : (r.coeff i:ℝ)*(denominator (packed r):ℝ)*y i.succ=
      (denominator (packed r):ℝ)*((r.coeff i:ℝ)*y i.succ) := by ring
  change -(r.rhs:ℝ)*(denominator (packed r):ℝ)*y 0+
    (∑ i,(r.coeff i:ℝ)*(denominator (packed r):ℝ)*y i.succ)=_
  simp_rw [comm]; unfold packed; ring

private theorem list_param {k : ℕ} (u : Fin k → Point n) (w : Fin k → ℕ) (a : Point n) :
    (Cell.mk a (List.ofFn u)).contains (a+∑ j,(w j:ℤ) • u j) := by
  let e := finCongr (List.length_ofFn (f:=u))
  refine ⟨fun j => w (e j),?_⟩
  funext i
  rw [param_sum]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,add_right_inj,List.get_ofFn]
  exact Equiv.sum_comp e (fun j => (w j:ℤ)*u j i)

theorem small_cell (A : List (Inequality n)) (x : Point n) (ok : inPoly A (rational x)) :
    let H : ℤ := 2^height (n+1) (rowBudget A)
    ∃ c : Cell n,c.contains x ∧ inPoly A (rational c.anchor) ∧
      (∀ v∈c.rays,inRec A (rational v)) ∧ c.rays.length≤rank A ∧
      (∀ i,|c.anchor i|≤(n+1:ℕ)*H) ∧ ∀ v∈c.rays,∀ i,|v i|≤H := by
  classical
  let S := rowBudget A
  let H : ℤ := 2^height (n+1) S
  let M (j : Fin A.length) := homogeneousRow (A.get j)
  let X : V (n+1) := Fin.cons 1 (realVec x)
  have nz : X≠0 := fun h => one_ne_zero (show (1:ℝ)=0 from congrFun h 0)
  have den (r : Inequality n) : (0:ℝ)<denominator (packed r) := by
    exact_mod_cast (Finset.prod_pos (s:=Finset.univ) (fun i _ => ((packed r i).den_pos)))
  let bits (i : Fin A.length) := payload (packed (A.get i))
  have sumBits : (∑ i,bits i)=S := by
    change (∑ i,payload (packed (A.get i)))=(A.map (fun r => payload (packed r))).sum
    rw [←List.sum_ofFn]; congr 1
    rw [show List.ofFn (fun i => payload (packed (A.get i)))=
      (List.ofFn A.get).map (fun r => payload (packed r)) from (List.map_ofFn A.get (fun r => payload (packed r))).symm]
    simp
  have bound (j i) : |M j i|≤(2:ℤ)^(bits j) := cleared_height _ _
  have cone (j) : value (M j) X≤0 := by
    rw [show M j=homogeneousRow (A.get j) from rfl,homogeneous_value]
    apply mul_nonpos_of_nonneg_of_nonpos (den _).le
    simp only [X,Fin.cons_succ,Fin.cons_zero,mul_one,sub_nonpos,realVec]
    exact_mod_cast ok (A.get j) (List.get_mem A j)
  obtain ⟨l,u,w,ind,pos,recs,width,_,sign,re⟩ := CubicMinorCones.decompose M bits bound X nz cone
  rw [sumBits] at width
  let U (j : Fin l) : Point n := fun i => u j i.succ
  let J := {j : Fin l // u j 0=0}
  let m (j : Fin l) : ℕ := if u j 0=0 then ⌊w j⌋₊ else 0
  let g (j) := w j-(m j:ℝ)
  have recon (i) : (∑ j,w j*(u j i:ℝ))=X i := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun re i
  have non (j) := sign j 0 (by change (0:ℝ)≤1; norm_num)
  have rem (j) : 0≤g j ∧ g j≤1 := by
    by_cases z : u j 0=0
    · simp only [g,m,if_pos z]; constructor
      · exact sub_nonneg.mpr (Nat.floor_le (pos j).le)
      · linarith only [Nat.lt_floor_add_one (w j)]
    · have hi : (1:ℝ)≤u j 0 := by exact_mod_cast (show (1:ℤ)≤u j 0 by have h := non j; omega)
      have sub := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => w j*(u j 0:ℝ))
        (fun j _ => mul_nonneg (pos j).le (by exact_mod_cast non j)) (Finset.mem_univ j)
      rw [recon] at sub
      simpa [g,m,z] using And.intro (pos j).le ((le_mul_of_one_le_right (pos j).le hi).trans sub)
  let a := x-∑ j,(m j:ℤ) • U j
  have ar (i) : (a i:ℝ)=∑ j,g j*(u j i.succ:ℝ) := by
    simp only [a,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_sub,
      Int.cast_sum,Int.cast_mul,Int.cast_natCast,g,sub_mul,Finset.sum_sub_distrib,U,recon,Pi.mul_apply,Pi.intCast_apply,X,Fin.cons_succ,realVec]
    rfl
  have time : (∑ j,g j*(u j 0:ℝ))=1 := by
    simp only [g,sub_mul,Finset.sum_sub_distrib,recon]
    have h (j) : (m j:ℝ)*(u j 0:ℝ)=0 := by by_cases z : u j 0=0 <;> simp [m,z]
    simp only [h,Finset.sum_const_zero,sub_zero]; rfl
  have row (j : Fin l) (r : Inequality n) (hr : r∈A) :
      (∑ i,(r.coeff i:ℝ)*(u j i.succ:ℝ))≤(r.rhs:ℝ)*(u j 0:ℝ) := by
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp hr
    have h := recs j i
    change value (homogeneousRow (A.get i)) _≤0 at h
    rw [eq,homogeneous_value] at h
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (den r))
  have anc : inPoly A (rational a) := by
    intro r hr
    change (∑ i,r.coeff i*(a i:ℚ))≤r.rhs
    apply (Rat.cast_le (K:=ℝ)).mp; push_cast
    simp_rw [ar,Finset.mul_sum]; rw [Finset.sum_comm]
    calc
      _ = ∑ j,g j*(∑ i,(r.coeff i:ℝ)*(u j i.succ:ℝ)) := by simp only [Finset.mul_sum,mul_left_comm]
      _ ≤ ∑ j,g j*((r.rhs:ℝ)*(u j 0:ℝ)) := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (row j r hr) (rem j).1)
      _ = _ := by simp_rw [mul_left_comm (g _) (r.rhs:ℝ),←Finset.mul_sum,time,mul_one]
  have lent : l≤n+1 := by simpa using ind.fintype_card_le_finrank
  have small (i) : |a i|≤(n+1:ℕ)*H := by
    suffices hh : |(a i:ℝ)|≤((n+1:ℕ):ℝ)*(H:ℝ) by exact_mod_cast hh
    rw [ar]
    calc
      _ ≤ ∑ j,|g j*(u j i.succ:ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin l,(H:ℝ) := Finset.sum_le_sum (fun j _ => by
        rw [abs_mul,abs_of_nonneg (rem j).1]
        exact (mul_le_mul_of_nonneg_right (rem j).2 (abs_nonneg _)).trans (by simpa using (show |(u j i.succ:ℝ)|≤(H:ℝ) by have hh : |u j i.succ|≤H := width j i.succ; exact_mod_cast hh)))
      _ ≤ _ := by simp; exact mul_le_mul_of_nonneg_right (by exact_mod_cast lent) (by dsimp [H]; positivity)
  let P (j : J) := U j.val
  have rec (j : J) : realVec (P j)∈realRecession A := by
    intro r hr; simpa [realVec,P,U,j.property] using row j.val r hr
  have li : LinearIndependent ℝ (fun j : J => realVec (P j)) := by
    have sub := ind.comp (fun j : J => j.val) Subtype.val_injective
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    apply Fintype.linearIndependent_iff.mp sub c _ j
    funext i; refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Subtype.property,Int.cast_zero,mul_zero,Finset.sum_const_zero,Pi.zero_apply]
      exact Finset.sum_eq_zero (fun t _ => by rw [t.property,Int.cast_zero,mul_zero])
    · simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.zero_apply] using congrFun hc k
  let V := Submodule.span ℝ (realRecession A)
  let z (j : J) : V := ⟨_,Submodule.subset_span (rec j)⟩
  have card : Fintype.card J≤rank A := (li.of_comp V.subtype (v:=z)).fintype_card_le_finrank
  let e := (Fintype.equivFin J).symm
  let rays := List.ofFn (P ∘ e)
  let c : Cell n := ⟨a,rays⟩
  have sumJ : (∑ j : J,(m j.val:ℤ) • U j.val)=∑ j,(m j:ℤ) • U j := by
    have t := Fintype.sum_subtype_add_sum_subtype (fun j => u j 0=0) (fun j => (m j:ℤ) • U j)
    have zero (j : {j : Fin l // ¬u j 0=0}) : (m j.val:ℤ) • U j.val=0 := by simp [m,j.property]
    simpa only [zero,Finset.sum_const_zero,add_zero] using t
  refine ⟨c,?_,anc,?_,by simpa [c,rays] using card,small,?_⟩
  · have h := list_param (P ∘ e) (fun j => m (e j).val) a
    have eq : ∑ j,(↑(m (e j).val):ℤ) • P (e j)=∑ j,(m j:ℤ) • U j := (Equiv.sum_comp e _).trans sumJ
    simpa only [Function.comp_apply,eq,a,sub_add_cancel] using h
  · intro v hv r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    have h := rec (e j) r hr
    change (∑ i,r.coeff i * ((P (e j) i:ℤ):ℚ))≤0
    change (∑ i,(r.coeff i:ℝ)*((P (e j) i:ℤ):ℝ))≤0 at h
    exact_mod_cast h
  · intro v hv i; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv; exact width _ _

/-- A short chart can be chosen through the actual threshold witness. The
integer parameters of that point are unrestricted. -/
theorem threshold_chart (A : List (Inequality n)) (f : Objective n) (t : ℚ) :
    (∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) ↔
    ∃ (c : Cell n) (w : Fin c.rays.length → ℕ),
      inPoly A (rational c.anchor) ∧ (∀ v∈c.rays,inRec A (rational v)) ∧
      c.rays.length≤rank A ∧
      (∀ i,|c.anchor i|≤(n+1:ℕ)*(2:ℤ)^height (n+1) (rowBudget A)) ∧
      (∀ v∈c.rays,∀ i,|v i|≤(2:ℤ)^height (n+1) (rowBudget A)) ∧
      evaluate (pullback c f) (intPoint w)≤t := by
  constructor
  · rintro ⟨x,hx,ht⟩
    obtain ⟨c,⟨w,hw⟩,ha,hr,hk,hb,hd⟩ := small_cell A x hx
    exact ⟨c,w,ha,hr,hk,hb,hd,by rwa [pullback_eval,hw]⟩
  · rintro ⟨c,w,ha,hr,_,_,_,ht⟩
    exact ⟨_,CubicCellBitBounds.chart_feasible A c ha hr w,by rwa [←pullback_eval]⟩

theorem rank_zero_point (A : List (Inequality n)) (f : Objective n) (t : ℚ)
    (rank0 : rank A=0) (yes : ∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) :
    ∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t ∧
      ∀ i,|x i|≤(n+1:ℕ)*(2:ℤ)^height (n+1) (rowBudget A) := by
  obtain ⟨x,hx,ht⟩ := yes
  obtain ⟨⟨a,r⟩,⟨w,eq⟩,ha,_,hk,small,_⟩ := small_cell A x hx
  dsimp only at hk; rw [rank0] at hk
  have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
  subst r; change a=x at eq; subst x
  exact ⟨a,ha,ht,small⟩

end CubicSmallFeasibleCells
