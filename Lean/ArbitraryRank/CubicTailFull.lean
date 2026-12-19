import CubicTail
import CubicTailRise

/-! Positive-tail Kronecker approximation in the precise rational
hull. The integer approximant itself belongs to the hull, including
when the target varies on an unlimited scale. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Kronecker
open Hyperreal
variable {ι : Type} [Fintype ι] {P : Op ι} {q y v m : Space ι}

theorem tail_zero (hq : StdV q) : Tail 0 q := by
  apply promote_tail StdMap.zero hq
  intro x _ b hb
  obtain ⟨t,m,ht,-,hm,ha⟩ := recurrence q
  exact ⟨t,m,ht hb.lim,hm,by rw [LinearMap.zero_apply,sub_zero];exact ha⟩

theorem Tail.raise (h : Tail P q) (hP : StdMap P) (hq : StdV q)
    (hv : StdV v) (ha : Approximates P q v) (i) : Tail (extend P i v) q := by
  apply promote_tail (std_extend hP hv) hq
  intro x hx b _
  obtain ⟨n,z,s,hn,he⟩ := ha _ ((hx i).sub (hP hx i))
  obtain ⟨t,m,ht,hm,hr⟩ := h (x+z) (b+s)
  refine ⟨t-s,m+n,lt_sub_iff_add_lt.mpr ht,hm.add hn,?_⟩
  have hh := hr.add he.tiny
  rw [zero_add] at hh
  rw [extend_apply,sub_smul]
  rw [map_add] at hh
  convert hh using 1
  abel

theorem Tail.cover {P : Op ι} (h : Tail P q) (hP : StdMap P) (hq : StdV q)
    (hy : y ∈ hull q) (b : ℝ*) :
    ∃ (t : ℝ*) (m : Space ι), b < t ∧ HIntV m ∧ TinyV (m - t • q - y) := by
  by_cases he : P y = y
  · simpa only [he] using h y b
  obtain ⟨j,v,hv,ha,hs⟩ := raise_hull hP hy he
  exact Tail.cover (h.raise hP hq hv ha j) (std_extend hP hv) hq hy b
termination_by (missing P).card
decreasing_by exact hs

theorem exact_hull {t : ℝ*} (hy : y ∈ hull q) (hm : HIntV m)
    (he : TinyV (m - t • q - y)) : m ∈ hull q := by
  apply in_hull.mpr
  intro l hl hlq
  obtain ⟨s,hs,-,hz⟩ := hl.clear
  have ha := hz.rat.std.eval he
  have hh := in_hull.mp hy hl hlq
  rw [map_zero,map_sub,map_sub,map_smul,LinearMap.smul_apply _ _ y,hh,smul_zero,
    LinearMap.smul_apply _ _ q,hlq,smul_zero,smul_zero,sub_zero,sub_zero] at ha
  have hn := (hz.hint hm).small (abs_lt.mpr
    ⟨Std.one.neg.near.lt ha (by norm_num),ha.lt Std.one.near zero_lt_one⟩)
  exact (mul_eq_zero.mp hn).resolve_left hs.ne'

theorem dense_hull (hq : StdV q) (hy : y ∈ hull q) :
    ∃ (t : ℝ*) (m : Space ι), Huge t ∧ HIntV m ∧ m ∈ hull q ∧ TinyV (m - t • q - y) := by
  obtain ⟨t,m,ht,hm,he⟩ := (tail_zero hq).cover StdMap.zero hq hy ω
  exact ⟨t,m,huge_omega.mono ht.le,hm,exact_hull hy hm he,he⟩

#print axioms dense_hull
end CubicMin.Kronecker
