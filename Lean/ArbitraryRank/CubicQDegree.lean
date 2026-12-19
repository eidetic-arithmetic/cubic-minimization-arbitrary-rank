import CubicQConvolution

/-! Detect the specialized degree and read the leading coefficient and signs at both ends. All computations are guarded by coefficient tests. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Polynomial
open RealQE (flag flag_true flag_false sg negEnd posEnd)
variable {A B C : Zone}

namespace Series
variable {f g : A → ℝ[X]} {n : A → ℕ}

theorem atMost (h : Series A f) (hn : Seen A n) :
    Says A (fun p => (f p).natDegree ≤ n p) := by
  obtain ⟨m,hm,em⟩ := h.bound
  refine (Says.each (P := fun p i => n p < i → (f p).coeff i = 0) hm.succ ?_).congr ?_
  · intro B j i hi _
    exact (Says.natLe (j.see hn).succ hi).imp (((h.pull j).coeff hi).eq Expr.zero)
  intro p
  rw [natDegree_le_iff_coeff_eq_zero]
  refine ⟨fun ht i hi => ?_,fun ht i _ => ht i⟩
  by_cases hh : i ≤ m p
  · exact ht i (Nat.lt_succ_of_le hh) hi
  exact coeff_eq_zero_of_natDegree_lt ((em p).trans_lt (lt_of_not_ge hh))

theorem exactly (h : Series A f) (hn : Seen A n) :
    Says A (fun p => (f p).natDegree = n p) := by
  refine ((h.atMost hn).and ((Says.natEq hn (Reads.const 0)).or
    (h.atMost (hn.sub (Reads.const 1))).no)).congr fun p => ?_
  omega

theorem select (h : Series A f) {a : A → ℕ → ℝ}
    (body : ∀ {B : Zone} (j : Wire B A) (i : B → ℕ), Seen B i →
      Expr B (fun p => a (j p) (i p))) :
    Expr A (fun p => a p (f p).natDegree) := by
  obtain ⟨m,hm,em⟩ := h.bound
  refine (Expr.sum (f := fun p i => flag ((f p).natDegree = i) * a p i) hm.succ
    (fun j i hi _ => Expr.mul ((h.pull j).exactly hi) (body j i hi))).congr fun p => ?_
  rw [Finset.sum_eq_single (f p).natDegree]
  · rw [flag_true rfl,one_mul]
  · intro i _ hi
    rw [flag_false hi.symm,zero_mul]
  · intro hx
    exact (hx (Finset.mem_range.mpr (Nat.lt_succ_of_le (em p)))).elim

theorem size (h : Series A f) : Expr A (fun p => ((f p).natDegree : ℝ)) :=
  h.select (a := fun _ i => (i : ℝ)) fun _ _ hi => Expr.nat hi

theorem lead (h : Series A f) : Expr A (fun p => (f p).leadingCoeff) :=
  h.select (a := fun p i => (f p).coeff i) fun j _ hi => (h.pull j).coeff hi

theorem front (h : Series A f) : Expr A (fun p => posEnd (f p)) := h.lead.sign
theorem back (h : Series A f) : Expr A (fun p => negEnd (f p)) := by
  refine (h.select (a := fun p i => sg ((f p).coeff i * (-1:ℝ)^i)) (fun j _ hi =>
    (((h.pull j).coeff hi).mul (Expr.one.neg.pow hi)).sign)).congr fun p => ?_
  rw [negEnd,posEnd,leadingCoeff_comp (by simp),leadingCoeff_neg,leadingCoeff_X]
  rfl

theorem lower (h : Series A f) (k : Series A g) :
    Says A (fun p => (f p).natDegree < (g p).natDegree) :=
  (h.size.lt k.size).congr fun _ => Nat.cast_lt

theorem gap (h : Series A f) (k : Series A g) :
    Expr A (fun p => (((g p).natDegree - (f p).natDegree : ℕ) : ℝ)) := by
  refine ((k.lower h).branch Expr.zero (k.size.sub h.size)).congr fun _ => ?_
  split
  · rename_i hx
    rw [Nat.sub_eq_zero_of_le hx.le,Nat.cast_zero]
  · rename_i hx
    exact (Nat.cast_sub (le_of_not_gt hx)).symm

theorem shift (h : Series A f) (k : Series A g) :
    Series A (fun p => X ^ ((g p).natDegree - (f p).natDegree)) := by
  obtain ⟨m,hm,em⟩ := k.bound
  refine make hm (fun p => by rw [natDegree_X_pow];exact (Nat.sub_le ..).trans (em p)) ?_
  intro B j i hi
  refine Expr.congr (((h.gap k).pull j).eq (Expr.nat hi)) fun _ => ?_
  simp only [flag,coeff_X_pow,Nat.cast_inj,eq_comm]

theorem trim (h : Series A f) (k : Series A g) :
    Series A (fun p => RealQE.trim (f p) (g p)) :=
  k.sub (h.mul ((const (k.lead.div h.lead)).mul (h.shift k)))

end Series

#print axioms Series.select
#print axioms Series.back
#print axioms Series.trim
end CubicMin.Machine.QE
