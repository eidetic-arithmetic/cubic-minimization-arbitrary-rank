import CubicLattice
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Simultaneous recurrence with an infinite multiplier. The rational walls
are respected exactly on the return to a face. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter Hyperreal

theorem Near.squeeze {x y a b : ℝ*} (hx : Near x a) (hy : Near y a)
    (h : x ≤ b) (h' : b ≤ y) : Near b a := by
  have hl : Lim b := by
    rcases le_total 0 b with hp|hp
    · exact hy.lim.of_le hp h'
    · simpa only [neg_neg] using (hx.lim.neg.of_le (neg_nonneg.mpr hp) (neg_le_neg h)).neg
  exact ⟨hl, le_antisymm (hl.near.le hy h') (hx.le hl.near h)⟩

theorem Near.of_abs_le {x y : ℝ*} (hy : Tiny y) (h : |x| ≤ y) : Tiny x := by
  rw [abs_le] at h
  exact Near.squeeze (by simpa using hy.neg) hy h.1 h.2

theorem ofSeq_hint (k : ℕ → ℤ) : HInt (ofSeq fun n => (k n : ℝ)) := by
  refine ⟨_, Track.ofReal (fun n => (k n : ℝ)), fun n => ⟨k n, ?_⟩⟩
  exact map_intCast coeRingHom _

theorem ofSeq_hint_nat (k : ℕ → ℕ) : HInt (ofSeq fun n => (k n : ℝ)) := by
  simpa only [Int.cast_natCast] using ofSeq_hint (fun n => (k n : ℤ))

theorem huge_omega : Huge ω :=
  huge_of_nonneg omega_pos.le (not_le_of_gt archimedeanClassMk_omega_neg)

variable {ι : Type} [Fintype ι]

theorem simultaneous (x : ι → ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ y : ι → ℤ, ∃ k : ℕ, n ≤ k ∧ ∀ i, |(k : ℝ) * x i - (y i : ℝ)| < 1 / (n : ℝ) := by
  let e := Fintype.equivFin ι
  obtain ⟨y,k,hk,-,h⟩ :=
    Real.exists_pi_nat_abs_mul_sub_lt (fun j => x (e.symm j)) (pow_pos hn 2)
  refine ⟨fun i => n * y (e i), n * k, Nat.le_mul_of_pos_right n hk, ?_⟩
  intro i
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh := mul_lt_mul_of_pos_left (h (e i)) hp
  rw [Equiv.symm_apply_apply, Nat.cast_pow, show (n : ℝ) * (1 / (n : ℝ)^2) = 1 / (n : ℝ) by
    field_simp] at hh
  rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hp]
  exact hh

theorem recurrence (x : Space ι) :
    ∃ t : ℝ*, ∃ m : Space ι, Huge t ∧ HInt t ∧ HIntV m ∧ TinyV (m - t • x) := by
  choose f hf using fun i => ofSeq_surjective (x i)
  choose y k hk h using fun n : ℕ => simultaneous (fun i => f i n) (n+1) (Nat.succ_pos _)
  let t := ofSeq fun n => (k n : ℝ)
  let m := fun i => ofSeq fun n => (y n i : ℝ)
  have ht : Huge t := by
    apply huge_omega.mono
    apply ofSeq_le_ofSeq.mpr
    exact Eventually.of_forall fun n => Nat.cast_le.mpr ((Nat.le_succ n).trans (hk n))
  refine ⟨t, m, ht, ofSeq_hint_nat k, fun i => ofSeq_hint (fun n => y n i), ?_⟩
  intro i
  change Tiny (m i - t * x i)
  have hw := (huge_omega.add Lim.one).inv
  apply Near.of_abs_le hw
  rw [abs_sub_comm, ← hf i, abs_le]
  have hw' : (ω + 1)⁻¹ = ofSeq (fun n => 1 / ((n+1 : ℕ) : ℝ)) := by
    simp only [Nat.cast_add, Nat.cast_one, one_div]
    rfl
  rw [hw']
  let a := fun n => (k n : ℝ) * f i n - (y n i : ℝ)
  change ofSeq (fun n => -(1 / ((n+1 : ℕ) : ℝ))) ≤ ofSeq a ∧
     ofSeq a ≤ ofSeq (fun n => 1 / ((n+1 : ℕ) : ℝ))
  exact ⟨ofSeq_le_ofSeq.mpr (Eventually.of_forall fun n => (abs_le.mp (h n i).le).1),
    ofSeq_le_ofSeq.mpr (Eventually.of_forall fun n => (abs_le.mp (h n i).le).2)⟩

def IntL (l : Form ι) : Prop := ∀ i, Zed (l (unitV i))
def RatL (l : Form ι) : Prop := ∀ i, RatVal (l (unitV i))

theorem IntL.rat {l : Form ι} (h : IntL l) : RatL l := fun i => (h i).rat
theorem RatL.std {l : Form ι} (h : RatL l) : StdL l := by
  intro x hx
  rw [Form.expand]
  exact Std.sum fun i _ => (hx i).mul (h i).std
theorem IntL.hint {l : Form ι} (hl : IntL l) {m : Space ι} (hm : HIntV m) : HInt (l m) := by
  rw [Form.expand]
  exact HInt.sum fun i _ => (hm i).mul (hl i).hint

theorem return_wall {m x : Space ι} {t : ℝ*} (ht : Huge t) (hm : HIntV m)
    (he : TinyV (m - t • x)) {l : Form ι} (hl : IntL l) (hx : 0 ≤ l x) :
    0 ≤ l m := by
  have hv := hl.rat.std.eval he
  rw [map_zero, map_sub, map_smul, smul_eq_mul] at hv
  by_contra! h
  have hn := (hl.hint hm).neg.gap (neg_pos.mpr h)
  have hp : -1 < l m - t * l x := Std.one.neg.near.lt hv (by norm_num)
  linarith only [hp, hn, mul_nonneg ht.pos.le hx]

#print axioms recurrence
end CubicMin
