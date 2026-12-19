import CubicSlicing

/-! Preferred points minimize the original numerator, breaking ties
by squared length in the original ambient coordinates. This rule stays
valid after taking an oblique slice. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι : Type} [Fintype ι] {x v : Space ι}

def measure (x : Space ι) : ℝ* := ∑ i, (x i)^2
def dot (v : Space ι) : Form ι := ∑ i, v i • coord i

theorem dot_apply (v x : Space ι) : dot v x = ∑ i, v i * x i := by
  simp [dot,LinearMap.sum_apply]

theorem dot_integral (hv : ZedV v) : IntL (dot v) := by
  intro j
  rw [dot_apply]
  exact Zed.sum fun i _ => (hv i).mul (unitV_zed j i)

theorem measure_nat (hx : ZedV x) : ∃ k : ℕ, measure x = k := by
  have hz : Zed (measure x) := Zed.sum fun i _ => by rw [sq]; exact (hx i).mul (hx i)
  obtain ⟨k,hk⟩ := hz
  have ht : (0 : ℝ*) ≤ measure x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hk,← Int.cast_zero (R := ℝ*),Int.cast_le] at ht
  exact ⟨k.toNat, by rw [hk,← Int.cast_natCast,Int.toNat_of_nonneg ht]⟩

theorem dot_self (x : Space ι) : dot x x = measure x := by simp [dot_apply,measure,sq]
theorem measure_pos (hx : x ≠ 0) : 0 < measure x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem measure_add (x v : Space ι) :
    measure (x+v) = measure x + 2 * dot v x + measure v := by
  simp only [measure,dot_apply,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem measure_sub (x v : Space ι) :
    measure (x-v) = measure x - 2 * dot v x + measure v := by
  simp only [measure,dot_apply,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem bounded_dot (hv : ZedV v) (h1 : measure x ≤ measure (x+v))
    (h2 : measure x ≤ measure (x-v)) : Lim (dot v x) := by
  rw [measure_add] at h1
  rw [measure_sub] at h2
  obtain ⟨k,hk⟩ := measure_nat hv
  apply (show Lim (measure v) by rw [hk];exact (Std.nat k).lim).of_abs_le
  rw [abs_le]
  constructor <;> linarith only [h1,h2]

variable {n k : ℕ} {p : Input n} {u : Space (Fin n)}
namespace Input

def Preferred (p : Input n) (x : Space (Fin n)) : Prop :=
  ∀ ⦃v⦄, ZedV v → p.admissible (x+v) →
    p.eval x ≤ p.eval (x+v) ∧ (p.eval x = p.eval (x+v) → measure x ≤ measure (x+v))

theorem preferred (hb : p.bounded) {z : ℤ} (hz : p.reaches z) :
    ∃ x, ZedV x ∧ p.admissible x ∧ p.eval x ≤ (z : ℝ*) ∧ p.Preferred x := by
  classical
  obtain ⟨b,hb',hz'⟩ := hz
  obtain ⟨a,ha⟩ := p.attained hb ⟨b,hb'⟩
  let S (x : Space (Fin n)) := ZedV x ∧ p.admissible x ∧ p.eval x = (p.numerator a : ℝ*)
  have hn : ∃ k : ℕ, ∃ x, S x ∧ measure x = k := by
    obtain ⟨k,hk⟩ := measure_nat (zvec_zed a)
    exact ⟨k,_,⟨zvec_zed a,(p.admissible_int a).mpr ha.1,p.eval_int a⟩,hk⟩
  obtain ⟨x,⟨hx,hh,he⟩,hm⟩ := Nat.find_spec hn
  refine ⟨x,hx,hh,?_,?_⟩
  · rw [he,Int.cast_le]
    exact ((p.value_le a b).mp (ha.2 b hb')).trans hz'
  intro v hv hv'
  refine ⟨?_,fun he' => ?_⟩
  · obtain ⟨w,hw⟩ := (hx.add hv).exact
    rw [he,← hw,eval_int,Int.cast_le]
    exact (p.value_le a w).mp (ha.2 w ((p.admissible_int w).mp (hw.symm ▸ hv')))
  · obtain ⟨k,hk⟩ := measure_nat (hx.add hv)
    rw [hm,hk,Nat.cast_le]
    exact Nat.find_min' hn ⟨_,⟨hx.add hv,hv',he'.symm.trans he⟩,hk⟩

end Input
#print axioms Input.preferred
end CubicMin
