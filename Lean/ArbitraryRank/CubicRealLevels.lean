import CubicRealBox
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The bounded integral-form condition reduces to a finite gcd
test, also for the zero form and the chart of dimension zero. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RCF
variable {ι Γ : Type} [Fintype ι] {k b : ℕ}

namespace Level

def row (a : ι → ℤ) : Form ι := ∑ i, (a i : ℝ*) • coord i

theorem eval (a : ι → ℤ) (x) : row a x = ∑ i, (a i : ℝ*) * x i := by
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply,coord_apply,smul_eq_mul]

theorem coeff (a : ι → ℤ) (i) : row a (unitV i) = (a i : ℝ*) := by
  classical
  simp [eval,unitV,Pi.single_apply]

theorem int (a : ι → ℤ) : IntL (row a) := fun i => ⟨a i,coeff a i⟩

theorem grid (a d : ι → ℤ) : row a (zvec d) = ((∑ i, a i * d i : ℤ) : ℝ*) := by
  simp [eval,zvec]

theorem image (a : ι → ℤ) (m : ℤ) :
    (∃ v, ZedV v ∧ row a v = (m : ℝ*)) ↔ Finset.univ.gcd a ∣ m := by
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨d,rfl⟩ := hv.exact
    rw [grid,Int.cast_inj] at he
    rw [← he]
    exact Finset.dvd_sum fun _ hi => dvd_mul_of_dvd_left (Finset.gcd_dvd hi) _
  · rintro ⟨t,rfl⟩
    obtain ⟨g,hg⟩ := Finset.univ.gcd_eq_sum_mul a
    refine ⟨_,zvec_zed (fun i => g i * t),?_⟩
    simp only [grid,hg,Finset.sum_mul,mul_assoc]

def allowed (a : ι → ℤ) (m : ℤ) : Bool := decide (Finset.univ.gcd a ∣ m)

def checkRow {y : Space Γ → Space ι} (v : Tuple y) (b : ℕ) (a : ι → ℤ) :
    Check fun x => |row a (y x)| ≤ (b : ℝ*) →
      ∃ w, ZedV w ∧ row a w = row a (y x) := by
  let t := v.form (int a).rat.alg
  let c := Check.any fun m : Small b =>
    ((Expr.int m.val).eq t).both (Check.value (allowed a m.val))
  refine ((t.abs.le (Expr.nat b)).imp c).congr fun x _ => ⟨?_,?_⟩
  · intro h hb
    obtain ⟨m,he,hd⟩ := h hb
    rw [← he,image]
    exact of_decide_eq_true hd
  · intro h hb
    obtain ⟨w,hw,he⟩ := h hb
    obtain ⟨m,hm⟩ := small_of (he ▸ (int a).eval hw) hb
    exact ⟨m,hm,decide_eq_true ((image a m.val).mp ⟨w,hw,he.trans hm.symm⟩)⟩

theorem represents {l : Form ι} (h : IntL l) (hh : ∀ j, |l (unitV j)| ≤ (b : ℝ*)) :
    ∃ a : ι → Small b, row (fun i => (a i).val) = l := by
  choose a ha using fun i => small_of (h i) (hh i)
  refine ⟨a,LinearMap.ext fun x => ?_⟩
  rw [eval,Form.expand]
  exact Finset.sum_congr rfl fun i _ => by rw [ha,mul_comm]

end Level

def Tuple.levels {y : Space Γ → Space (Fin k)} (v : Tuple y) (b : ℕ) :
    Check fun x => Levels b (y x) := by
  refine (Check.each (fun a : Fin k → Small b =>
    Level.checkRow v b fun i => (a i).val)).congr fun x _ => ⟨?_,?_⟩
  · intro h l hl hb
    obtain ⟨a,rfl⟩ := Level.represents hl hb
    exact h a
  · intro h a
    exact h (Level.int _) fun j => by rw [Level.coeff];exact small_bound (a j)

#print axioms Tuple.levels
end CubicMin.RCF
