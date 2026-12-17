import CubicRootSeparation
import Mathlib.Analysis.SpecificLimits.Basic

namespace CubicPencilHeight
open Matrix Polynomial Filter
open scoped Topology BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Pencil (ι : Type*) := Fin 3 → Matrix ι ι ℤ
abbrev Index (ι : Type*) [Fintype ι] := Fin (Fintype.card ι+1)
abbrev Terms (ι : Type*) := Equiv.Perm ι × (ι → Fin 3)
def indicator (j k : Fin 3) : ℕ := if j=k then 1 else 0
def factor (N t : ℝ) (c : Fin 3) := N^indicator c 1*t^indicator c 2
def matrixAt (A : Pencil ι) (N t : ℝ) : Matrix ι ι ℝ := fun i j => ∑ c,(A c i j:ℝ)*factor N t c
def count (f : ι → Fin 3) (k : Fin 3) : Index ι :=
  ⟨∑ i,indicator (f i) k,by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show indicator (f i) k≤1 by simp [indicator]; split <;> decide)
    simpa using Nat.lt_succ_of_le h⟩
def weight (A : Pencil ι) (v : Terms ι) : ℤ :=
  (Equiv.Perm.sign v.1:ℤ)*∏ i,A (v.2 i) (v.1 i) i
def coeff (A : Pencil ι) (i j : Index ι) : ℤ :=
  ∑ v : Terms ι,if count v.2 1=i ∧ count v.2 2=j then weight A v else 0
noncomputable def row (A : Pencil ι) (i : Index ι) : ℤ[X] :=
  ∑ j : Index ι,monomial j.val (coeff A i j)
def rowVal (A : Pencil ι) (i : Index ι) (t : ℝ) := ∑ j : Index ι,(coeff A i j:ℝ)*t^j.val

theorem row_coeff (A : Pencil ι) (i j : Index ι) : (row A i).coeff j.val=coeff A i j := by
  classical
  simp only [row,Polynomial.finset_sum_coeff,coeff_monomial]
  simp only [←Fin.ext_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem row_eval (A : Pencil ι) (i : Index ι) (t : ℝ) :
    ((row A i).map (Int.castRingHom ℝ)).eval t=rowVal A i t := by
  simp [row,rowVal,Polynomial.eval_finset_sum,Polynomial.map_sum]

theorem determinant (A : Pencil ι) (N t : ℝ) :
    (matrixAt A N t).det=∑ i : Index ι,N^i.val*rowVal A i t := by
  classical
  have atoms (s : Equiv.Perm ι) (f : ι → Fin 3) :
      (∏ i,(A (f i) (s i) i:ℝ)*factor N t (f i))=
      (∏ i,(A (f i) (s i) i:ℝ))*N^(count f 1).val*t^(count f 2).val := by
    simp only [factor,count,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]; ring
  have ex : (matrixAt A N t).det=∑ v : Terms ι,(weight A v:ℝ)*N^(count v.2 1).val*t^(count v.2 2).val := by
    rw [Matrix.det_apply,Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro s _
    change _ • (∏ i,∑ c,(A c (s i) i:ℝ)*factor N t c)=_
    rw [Fintype.prod_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl; intro f _
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h|h <;> simp [h,atoms,weight,Int.cast_prod]
  rw [ex]
  symm
  simp only [rowVal,coeff,Int.cast_sum,apply_ite Int.cast,Int.cast_zero,Finset.mul_sum,Finset.sum_mul,
    ite_mul,zero_mul,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  calc
    _ = ∑ v : Terms ι,∑ j : Index ι,∑ i : Index ι,
      if count v.2 1=i ∧ count v.2 2=j then N^i.val*((weight A v:ℝ)*t^j.val) else 0 := by
        simp_rw [Finset.sum_comm (γ:=Terms ι)]
    _ = _ := by
      apply Finset.sum_congr rfl; intro v _
      simp only [ite_and,Finset.sum_ite_eq,Finset.mem_univ,if_true]; ring

def cap (ι : Type*) [Fintype ι] (H : ℤ) : ℤ :=
  (Fintype.card ι).factorial*3^(Fintype.card ι)*H^(Fintype.card ι)

theorem coeff_bound (A : Pencil ι) (H : ℤ) (hn : 0≤H) (bd : ∀ c i j,|A c i j|≤H)
    (i j : Index ι) : |coeff A i j|≤cap ι H := by
  classical
  have wt (v : Terms ι) : |weight A v|≤H^Fintype.card ι := by
    have p := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => abs_nonneg (A (v.2 i) (v.1 i) i)) (fun i _ => bd (v.2 i) (v.1 i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign v.1) with h|h <;> simpa [weight,h,Finset.abs_prod] using p
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g:=fun _ : Terms ι => H^Fintype.card ι) (fun v _ => ?_)).trans_eq
  · simp [cap,Terms,Fintype.card_perm]
  · split <;> first | exact wt v | simpa using pow_nonneg hn (Fintype.card ι)

theorem height (A : Pencil ι) (H : ℤ) (hn : 0≤H) (bd : ∀ c i j,|A c i j|≤H) (i : Index ι) (k : ℕ) :
    |(row A i).coeff k|≤cap ι H := by
  by_cases hk : k<Fintype.card ι+1
  · exact (row_coeff A i ⟨k,hk⟩) ▸ coeff_bound A H hn bd i ⟨k,hk⟩
  · have diff (j : Index ι) : j.val≠k := by have := j.isLt; omega
    simp [row,Polynomial.finset_sum_coeff,coeff_monomial,diff,cap,hn]; positivity

private theorem row_zero (A : Pencil ι) (i : Index ι) (h : row A i=0) (t : ℝ) : rowVal A i t=0 := by
  rw [←row_eval,h]; simp

/-- A bounded limiting root of a regular integral pencil satisfies a
nonzero integer equation with the same coefficient-height bound. -/
theorem limit_root (A : Pencil ι) (regular : ∃ u t : ℝ,(matrixAt A u t).det≠0)
    (y : ℕ → ℝ) (a : ℝ) (limit : Tendsto y atTop (𝓝 a))
    (zero : ∀ m : ℕ,(matrixAt A ((m:ℝ)+1) (y m)).det=0) :
    ∃ i : Index ι,row A i≠0 ∧ ((row A i).map (Int.castRingHom ℝ)).IsRoot a := by
  classical
  let J := Finset.univ.filter (fun i : Index ι => row A i≠0)
  have ne : J.Nonempty := by
    by_contra none
    obtain ⟨u,t,h⟩ := regular
    apply h; rw [determinant]; apply Finset.sum_eq_zero; intro j _
    have z : row A j=0 := by
      by_contra nz; exact none ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩
    rw [row_zero _ _ z,mul_zero]
  let k := J.max' ne
  have km : k∈J := Finset.max'_mem _ _
  have kn : row A k≠0 := (Finset.mem_filter.mp km).2
  have high (i : Index ι) (h : k < i) : row A i=0 := by
    by_contra nz
    exact (not_le_of_gt h) (J.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩))
  let u := fun m : ℕ => (m:ℝ)+1
  let s := fun m : ℕ => (u m)⁻¹
  have slim : Tendsto s atTop (𝓝 0) := by simpa [s,u,one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
  have prod (m : ℕ) (i : Index ι) (h : i≤k) : (u m)^i.val/(u m)^k.val=(s m)^(k.val-i.val) := by
    have nz : u m≠0 := by dsimp [u]; positivity
    have E : (u m)^k.val=(u m)^(k.val-i.val)*(u m)^i.val := by rw [←pow_add,Nat.sub_add_cancel h]
    rw [E]
    simp [s,div_eq_mul_inv,nz,mul_assoc,mul_comm,mul_left_comm]
  have normalized (m : ℕ) : (∑ i : Index ι,if i≤k then (s m)^(k.val-i.val)*rowVal A i (y m) else 0)=0 := by
    have base := zero m; rw [determinant] at base
    calc
      _ = ∑ i : Index ι,(u m)^i.val*rowVal A i (y m)/(u m)^k.val := by
        apply Finset.sum_congr rfl; intro i _
        by_cases h : i≤k
        · rw [if_pos h,←prod m i h]; ring
        · rw [if_neg h,row_zero _ _ (high i (lt_of_not_ge h)),mul_zero,zero_div]
      _ = _ := by rw [←Finset.sum_div,show (∑ i : Index ι,(u m)^i.val*rowVal A i (y m))=0 from base,zero_div]
  have single (i : Index ι) :
      Tendsto (fun m => if i≤k then (s m)^(k.val-i.val)*rowVal A i (y m) else 0)
        atTop (𝓝 (if i=k then rowVal A k a else 0)) := by
    have rl : Tendsto (fun m => rowVal A i (y m)) atTop (𝓝 (rowVal A i a)) := by
      apply tendsto_finset_sum; intro j _; exact tendsto_const_nhds.mul (limit.pow _)
    rcases lt_trichotomy i k with h|rfl|h
    · have d : 0 < k.val-i.val := Nat.sub_pos_of_lt h
      simpa [h.le,ne_of_lt h,zero_pow d.ne'] using (slim.pow (k.val-i.val)).mul rl
    · simpa using rl
    · simp [not_le.mpr h,(ne_of_gt h),tendsto_const_nhds]
  have lim := tendsto_finset_sum Finset.univ (fun i _ => single i)
  have goal : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (rowVal A k a)) := by
    simpa only [normalized,Finset.sum_ite_eq',Finset.mem_univ,if_true] using lim
  refine ⟨k,kn,?_⟩
  change ((row A k).map (Int.castRingHom ℝ)).eval a=0
  rw [row_eval]; exact tendsto_nhds_unique goal tendsto_const_nhds

theorem limiting_gap (A : Pencil ι) (H : ℤ) (hn : 0≤H) (bd : ∀ c i j,|A c i j|≤H)
    (regular : ∃ u t : ℝ,(matrixAt A u t).det≠0) (y : ℕ → ℝ) (a : ℝ) (nz : a≠0)
    (limit : Tendsto y atTop (𝓝 a)) (zero : ∀ m : ℕ,(matrixAt A ((m:ℝ)+1) (y m)).det=0) :
    1/(((cap ι H:ℤ):ℝ)+1) < |a| := by
  obtain ⟨i,ne,root⟩ := limit_root A regular y a limit zero
  exact CubicRootSeparation.small_root _ ne _ (by unfold cap; positivity) (height A H hn bd i) a nz root

end CubicPencilHeight
