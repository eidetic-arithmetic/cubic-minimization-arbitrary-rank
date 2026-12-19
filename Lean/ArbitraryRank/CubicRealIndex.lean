import CubicRealPole

/-! The Sturm–Tarski formula. Reciprocation exchanges the two
arguments of the index. Euclidean remainders ensure descent. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Polynomial
variable {x : ℝ} {p q : ℝ[X]}

def zeros (p : ℝ[X]) := p.roots.toFinset

theorem mem_zeros (hp : p ≠ 0) : x ∈ zeros p ↔ p.eval x = 0 := by
  rw [zeros,Multiset.mem_toFinset,mem_roots hp,IsRoot]

def index (p q : ℝ[X]) : ℝ := ∑ x ∈ zeros p, charge x p q

theorem index_zero (h : p.natDegree = 0) (q) : index p q = 0 := by
  rw [eq_C_of_natDegree_eq_zero h]
  simp [index,zeros]

theorem index_mod (p q : ℝ[X]) : index p (q%p) = index p q :=
  Finset.sum_congr rfl fun x _ => charge_mod x p q

theorem charge_off (h : x ∉ zeros p) (q) : charge x p q = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  exact charge_nonroot (mt (mem_zeros hp).mpr h) q

theorem index_reciprocity (p q : ℝ[X]) :
    index p q + index q p = posEnd (p*q) - negEnd (p*q) := by
  let s := zeros p ∪ zeros q
  have h (x) (hx : x ∉ s) : jump (p*q) x = 0 := by
    rw [← charge_both,charge_off (p := p) (fun he => hx (Finset.mem_union_left _ he)),
      charge_off (p := q) (fun he => hx (Finset.mem_union_right _ he)),add_zero]
  have hp : index p q = ∑ x ∈ s, charge x p q :=
    Finset.sum_subset Finset.subset_union_left fun _ _ hx => charge_off hx q
  have hq : index q p = ∑ x ∈ s, charge x q p :=
    Finset.sum_subset Finset.subset_union_right fun _ _ hx => charge_off hx p
  rw [hp,hq,← Finset.sum_add_distrib,← sum_jumps h]
  exact Finset.sum_congr rfl fun x _ => charge_both x p q

theorem index_step (p q : ℝ[X]) :
    index p q = posEnd (p*(q%p)) - negEnd (p*(q%p)) - index (q%p) p := by
  rw [eq_sub_iff_add_eq,← index_reciprocity,index_mod]

theorem linear_charge (x : ℝ) (u v : ℝ[X]) (hu : u.eval x ≠ 0) :
    charge x ((X-C x)*u) v = 2 * sg (u.eval x) * sg (v.eval x) := by
  by_cases hv : v.eval x = 0
  · obtain ⟨w,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot v x from hv)
    rw [charge_cancel,charge_nonroot hu,hv,sg_zero,mul_zero]
  rw [charge_at (by simp) hv,jump,after_mul,before_mul,after_mul,before_mul,
    after_factor,before_factor,after_eq hu,before_eq hu,after_eq hv,before_eq hv]
  ring

theorem derivative_charge (h : x ∈ zeros p) (q : ℝ[X]) :
    charge x p (derivative p * q) = 2 * sg (q.eval x) := by
  have hm := Multiset.mem_toFinset.mp h
  have hp := ne_zero_of_mem_roots hm
  obtain ⟨u,he,hu⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp x
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    ((rootMultiplicity_pos hp).mpr (isRoot_of_mem_roots hm)).ne'
  have hx : u.eval x ≠ 0 := mt dvd_iff_isRoot.mpr hu
  rw [hn] at he
  let v := (C ((n+1:ℕ):ℝ)*u + (X-C x)*derivative u)*q
  have hv : derivative p * q = (X-C x)^n * v := by
    rw [he,derivative_mul,derivative_X_sub_C_pow,Nat.succ_sub_one,pow_succ]
    dsimp only [v]
    ring
  rw [hv,he,pow_succ,mul_assoc,cancel_pow,linear_charge x u v hx]
  have hv' : v.eval x = ((n+1:ℕ):ℝ) * u.eval x * q.eval x := by simp [v]
  rw [hv',sg_mul,sg_mul,sg_pos (by positivity : 0 < ((n+1:ℕ):ℝ)),one_mul,
    ← mul_assoc, mul_assoc 2,sg_square hx,mul_one]

theorem tarski (p q : ℝ[X]) :
    index p (derivative p * q) = 2 * ∑ x ∈ zeros p, sg (q.eval x) := by
  rw [index,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hx => derivative_charge hx q

#print axioms index_step
#print axioms tarski
end CubicMin.RealQE
