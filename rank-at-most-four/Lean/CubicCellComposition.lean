import CubicOccupiedSlab
namespace CubicCellComposition
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction CubicOccupiedSlab RationalProjection
open scoped BigOperators
variable {n : ℕ}

def linear (c : Cell n) : Point c.rays.length →ₗ[ℤ] Point n where
  toFun z i := ∑ j,z j*c.rays.get j i
  map_add' x y := by ext l; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a x := by ext l; simp [Finset.mul_sum,mul_assoc]

def image (c : Cell n) (b : Cell c.rays.length) : Cell n :=
  ⟨c.anchor+linear c b.anchor,b.rays.map (linear c)⟩

theorem formula (c : Cell n) (u : Fin c.rays.length → ℕ) : param c.anchor c.rays u=c.anchor+linear c (intPoint u) := by
  ext i; rw [param_sum]; rfl

theorem param_eq (c : Cell n) (b : Cell c.rays.length) (u : Fin b.rays.length → ℕ) :
    ∃ v,param (image c b).anchor (image c b).rays v=c.anchor+linear c (param b.anchor b.rays u) := by
  let e := finCongr (show (image c b).rays.length=b.rays.length by simp [image])
  use fun i => u (e i)
  have E (i : Fin (image c b).rays.length) : (image c b).rays.get i=linear c (b.rays.get (e i)) := by simp [image,e,List.get_eq_getElem]
  have bsum : param b.anchor b.rays u=b.anchor+∑ j,(u j:ℤ) • b.rays.get j := by
    ext i; simp [param_sum,Finset.sum_apply]
  rw [bsum,map_add,map_sum]
  simp only [map_smul]
  ext l; rw [param_sum]
  change (c.anchor l+linear c b.anchor l)+_=c.anchor l+(linear c b.anchor l+_)
  rw [add_assoc]; congr 2
  simp only [E,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul]; exact (e.sum_comp (fun j => (u j:ℤ)*linear c (b.rays.get j) l))

theorem dot_eq (c : Cell n) (a : Fin n → ℚ) (v : Point c.rays.length) :
    dot a (rational (linear c v))=∑ i,(v i:ℚ)*dot a (rational (c.rays.get i)) := by
  simp only [dot,linear,LinearMap.coe_mk,AddHom.coe_mk,rational,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro i _; ring

theorem bound (c : Cell n) (k : c.rays.length≤4) (W B : ℕ)
    (r : ∀ j i,|(c.rays.get j) i|≤(2:ℤ)^W) (v : Point c.rays.length) (sz : ∀ i,|v i|≤(2:ℤ)^B) (i : Fin n) :
    |linear c v i|≤(2:ℤ)^(W+B+2) := by
  have prod (j) : |v j*c.rays.get j i|≤(2:ℤ)^B*(2:ℤ)^W := by rw [abs_mul]; exact mul_le_mul (sz j) (r j i) (abs_nonneg _) (by positivity)
  change |∑ j,v j*c.rays.get j i|≤_
  apply (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => prod j)).trans _)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast k : (c.rays.length:ℤ)≤4) (by positivity)).trans_eq
  rw [pow_add,pow_add]; ring

theorem fits (A : List (Inequality n)) (c : Cell n) (W : ℕ) (hc : Fits A c W) (k : c.rays.length≤4)
    (b : Cell c.rays.length) (B : ℕ) (anchor : TernarySlices.nonneg b.anchor) (dir : ∀ v∈b.rays,TernarySlices.nonneg v)
    (anc : ∀ i,|b.anchor i|≤(2:ℤ)^B) (ray : ∀ v∈b.rays,∀ i,|v i|≤(2:ℤ)^B) :
    Fits A (image c b) (W+B+3) := by
  have recession (v : Point c.rays.length) (nn : TernarySlices.nonneg v) : inRec A (rational (linear c v)) := by
    intro r hr
    rw [dot_eq]; exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast nn j) (hc.2.1 _ (List.get_mem ..) _ hr))
  refine ⟨?_,?_,?_,?_⟩
  · let u := fun j => (b.anchor j).toNat
    have eq : intPoint u=b.anchor := funext fun j => Int.toNat_of_nonneg (anchor j)
    have h := CubicCellBitBounds.chart_feasible A c hc.1 hc.2.1 u
    rwa [formula,eq] at h
  · intro v hv; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv; exact recession w (dir _ hw)
  · intro i
    have h := bound c k W B hc.2.2.2 b.anchor anc i
    have w : (2:ℤ)^W≤(2:ℤ)^(W+B+2) := pow_le_pow_right₀ (by decide) (by omega)
    apply (abs_add_le ..).trans
    rw [show W+B+3=(W+B+2)+1 by omega,pow_succ]; linarith only [(hc.2.2.1 i).trans w,h]
  · intro j i
    obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.get_mem (image c b).rays j)
    rw [←e]; exact (bound c k W B hc.2.2.2 v (ray v hv) i).trans (pow_le_pow_right₀ (by decide) (by omega))

end CubicCellComposition
