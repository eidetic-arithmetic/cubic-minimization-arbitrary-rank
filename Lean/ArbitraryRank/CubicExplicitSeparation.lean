import CubicExplicitStandard
import CubicExplicitCost

/-! Uniform logarithmic lower bound for nondegenerate sums of units. The slope can be arbitrarily small. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)


def increment (s b : ℕ) := fee b (ratios (s+2) b)
def loss : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s+1, b => loss s (b + 2*increment s b) + (s+1)*increment s b

theorem lose_one {s n c C : ℕ} {H z x y : ℝ} (hH : 0 ≤ H)
    (hx : x ≤ y + c) (hy : y ≤ z + s*(H+c)/(n+1) + C) :
    x ≤ z + ((s+1:ℕ):ℝ)*H/(n+1) + ((C+(s+1)*c:ℕ):ℝ) := by
  push_cast
  have hd : (0:ℝ) ≤ H/(n+1) := by positivity
  have he : (s:ℝ)*c/(n+1) ≤ (s:ℝ)*c := div_le_self (by positivity) (by simp)
  rw [mul_add,add_div] at hy
  rw [add_mul,one_mul,add_div]
  linarith

def separated (K : Type) [Field K] [NumberField K] (s : ℕ) :=
  ∀ {ι : Type} [Fintype ι] {b n : ℕ} {T : Finset (FinitePlace K)} {H : ℝ}, Data K b →
    card ι ≤ s → card ι + 1 ≤ b → n ≤ b → price T ≤ b → 0 ≤ H →
    ∀ {x : ι → K}, Live x → (∀ i, UnitAt T (x i)) → (∀ i, logHeight₁ (x i) ≤ H) →
    ∀ w : InfinitePlace K, ∀ k, Real.log (w (x k)) ≤
      Real.log (w (∑ i, x i)) + s*H/(n+1) + loss s b

theorem separation (A : EffectiveSubspace.Statement)
    (K : Type) [Field K] [NumberField K] (s : ℕ) : separated K s := by
  induction s with
  | zero =>
    intro ι _ b n T H h hc hb hn ht hH x hl hu hh w k
    have : Nonempty ι := ⟨k⟩
    exact (not_lt_of_ge hc Fintype.card_pos).elim
  | succ s ih =>
    intro ι _ b n T H h hc hb hn ht hH x hl hu hh w k
    by_cases h₂ : 2 ≤ card ι
    · rcases le_or_gt (w (∑ i, x i) / w (x k))
        (Real.exp (-(1/((n:ℝ)+1)) * logHeight x)) with e|e
      · obtain ⟨i,j,hk,hr⟩ := (near_pair A h hb h₂ hn hc ht hl hu w k e).exchange k
        obtain ⟨U,hp,hz⟩ := merge_places h ht hl hu i j hr
        have he := Fintype.card_congr (Equiv.optionSubtypeNe i)
        rw [Fintype.card_option] at he
        have hb' : b ≤ b + 2 * increment s b := Nat.le_add_right ..
        have hy := ih (h.mono hb') (by omega) (by omega) (hn.trans hb') hp
          (add_nonneg hH (Nat.cast_nonneg _)) (hl.merge_ok i j) hz (merge_cost h hl hh i j hr)
          w ⟨k,hk⟩
        rw [merge_total] at hy
        rw [loss]
        exact lose_one hH (merge_at h hl i j hr w ⟨k,hk⟩) hy
      exact le_add_of_le_of_nonneg (easy hc hH hh hl w k e) (Nat.cast_nonneg _)
    have he : ∑ i, x i = x k := Finset.sum_eq_single k (fun i _ hi => (hi
      (Fintype.card_le_one_iff.mp (by omega) i k)).elim) (fun h' => (h' (Finset.mem_univ _)).elim)
    rw [he]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)

#print axioms separation
end CubicMin.Explicit
