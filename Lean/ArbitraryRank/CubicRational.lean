import CubicFlat
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Rational linear descent. A nonzero solution to a homogeneous system
of rational linear equations yields a nonzero integer solution. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Module
variable {ι : Type} {l : Form ι} {v x : Space ι} {a : ℝ*}

theorem RatVal.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ*}
    (hf : ∀ i ∈ s, RatVal (f i)) : RatVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Zed.zero.rat
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add (ih fun j h => hf j (Finset.mem_insert_of_mem h))

theorem RatVal.div {b : ℝ*} (ha : RatVal a) (hb : RatVal b) : RatVal (a/b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m/n,by simp⟩

theorem RatVal.neg (ha : RatVal a) : RatVal (-a) := by simpa using Zed.zero.rat.sub ha

theorem RatV.add (hx : RatV x) (hv : RatV v) : RatV (x+v) := fun i => (hx i).add (hv i)
theorem RatV.sub (hx : RatV x) (hv : RatV v) : RatV (x-v) := fun i => (hx i).sub (hv i)
theorem RatV.smul (hx : RatV x) (ha : RatVal a) : RatV (a • x) := fun i => ha.mul (hx i)

variable [Fintype ι]

theorem RatL.eval (hl : RatL l) (hx : RatV x) : RatVal (l x) := by
  rw [Form.expand]
  exact RatVal.sum fun i _ => (hx i).mul (hl i)

theorem RatV.clear (hx : RatV x) : ∃ s : ℝ*, 0 < s ∧ Zed s ∧ ZedV (s • x) := by
  classical
  choose f hf using hx
  let d := fun i => (f i).den
  let s := ∏ i, d i
  have hs : 0 < s := Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨s, Nat.cast_pos.mpr hs, ⟨s,by simp⟩, fun i => ?_⟩
  have ht : (d i : ℝ*) * (f i : ℝ*) = ((f i).num : ℝ*) := by
    simpa only [d, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using congrArg (fun q : ℚ => (q : ℝ*)) (Rat.den_mul_eq_num (f i))
  let k := ∏ j ∈ Finset.univ.erase i, d j
  have he : s = k * d i := (Finset.prod_erase_mul _ d (Finset.mem_univ i)).symm
  refine ⟨(k : ℤ) * (f i).num,?_⟩
  rw [Pi.smul_apply,smul_eq_mul,hf,he,Nat.cast_mul,mul_assoc,ht,Int.cast_mul,Int.cast_natCast]

def extract (φ : Dual ℚ ℝ*) (x : Space ι) : Space ι := fun i => φ (x i)
omit [Fintype ι] in
theorem extract_rat (φ : Dual ℚ ℝ*) (x : Space ι) : RatV (extract φ x) :=
  fun i => ⟨φ (x i),rfl⟩

theorem RatL.extract (hl : RatL l) (φ : Dual ℚ ℝ*) (x : Space ι) :
    l (CubicMin.extract φ x) = (φ (l x) : ℝ*) := by
  rw [Form.expand, Form.expand l x, map_sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨a,ha⟩ := hl i
  rw [ha, mul_comm (x i), ← Rat.smul_def, map_smul, smul_eq_mul, Rat.cast_mul, mul_comm]
  rfl

theorem clear_relations (hx : x ≠ 0) :
    ∃ v : Space ι, ZedV v ∧ v ≠ 0 ∧ ∀ ⦃l⦄, RatL l → l x = 0 → l v = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨φ,hφ⟩ := Projective.exists_dual_eq_one ℚ (show x i ≠ 0 from hi)
  obtain ⟨s,hs,-,hv⟩ := (extract_rat φ x).clear
  refine ⟨_,hv,?_,?_⟩
  · intro he
    have h0 := congrFun he i
    simp [extract,hφ,hs.ne'] at h0
  · intro l hl h
    rw [map_smul,hl.extract,h,map_zero,Rat.cast_zero,smul_zero]

theorem RatL.clear (hl : RatL l) : ∃ t, 0 < t ∧ Zed t ∧ IntL (t • l) :=
  RatV.clear (x := fun i => l (unitV i)) hl

theorem free_iff_int :
    Free x ↔ ∀ ⦃l : Form ι⦄, IntL l → Lim (l x) → ∀ v, l v = 0 := by
  refine ⟨fun h _ hl => h hl.rat, ?_⟩
  intro h l hl he v
  obtain ⟨t,ht,ht',hl'⟩ := hl.clear
  have hz := h hl' (ht'.std.lim.mul he) v
  exact (mul_eq_zero.mp (show t * l v = 0 from hz)).resolve_left ht.ne'

#print axioms clear_relations
end CubicMin
