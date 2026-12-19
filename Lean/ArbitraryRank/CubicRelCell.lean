import CubicRelLink

/-! Finite interval labels for a separated set of positive algebraic numbers. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois



variable {H T : ℕ} {a b : K}

def index (T : ℕ) (a : K) := ⌊‖embed a‖ * (T : ℝ)⌋₊

theorem index_lt (h : ‖embed a‖ ≤ (H : ℝ)) (T : ℕ) :
    index T a < H*T+1 := by
  apply (Nat.floor_lt (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg T))).mpr
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
    (lt_add_one _)

theorem index_close (ha : realC ‖embed a‖ = embed a) (hb : realC ‖embed b‖ = embed b)
    (he : index T a = index T b) : ‖embed (a-b)‖ * (T : ℝ) < 1 := by
  have hn : ‖embed (a-b)‖ = |‖embed a‖-‖embed b‖| := by
    have ht : embed (a-b) = realC (‖embed a‖-‖embed b‖) := by rw [map_sub,map_sub,ha,hb]
    rw [ht]
    exact (Complex.norm_real _).trans (Real.norm_eq_abs _)
  have lt (z : K) : ‖embed z‖ * T < (index T z : ℝ) + 1 := Nat.lt_floor_add_one _
  have le (z : K) : (index T z : ℝ) ≤ ‖embed z‖ * T :=
    Nat.floor_le (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg T))
  have hl := lt a
  have hg := le a
  rw [he] at hl hg
  rw [hn,← abs_of_nonneg (Nat.cast_nonneg T : 0 ≤ (T : ℝ)),← abs_mul,
    sub_mul,abs_lt]
  constructor <;> linarith [le b,lt b]

#print axioms index_lt
#print axioms index_close
end CubicMin.Machine.Relation
