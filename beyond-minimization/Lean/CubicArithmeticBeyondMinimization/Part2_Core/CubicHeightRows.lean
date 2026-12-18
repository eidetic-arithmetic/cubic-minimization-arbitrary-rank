import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightTrace
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightLink

/-! A family in 6m+3 integer coordinates. All constraints are linear after the indicated substitution. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard CubicMin.Hard.Trip


/-- One unconstrained integer triple stands for the coset 1 + 4·2ʲ·w. -/
def first (j : ℕ) (w : Trip) : Trip := shift one (dyad j) w

theorem realized (j n : ℕ) : (∃ w, first j w = power n) ↔ period j ∣ n := by
  rw [← linked_power j 0 n, zero_add]
  simp only [linked,first,power,eq_comm]

inductive Stack : ℕ → Type
  | base (w : Trip) : Stack 0
  | put {m : ℕ} (w y : Trip) (tail : Stack m) : Stack (m+1)

namespace Stack

variable {m : ℕ}

/-- The first-field triple at the head and its integer trace. -/
def head (j : ℕ) : {m : ℕ} → Stack m → Trip
  | _, .base w => first j w
  | _, .put w _ _ => first j w

def X (j : ℕ) (s : Stack m) : ℤ := traceA (s.head j)

def prev (j : ℕ) : {m : ℕ} → Stack m → ℤ
  | _, .base w => traceA (first j w)
  | _, .put _ _ t => X j t

def value (j : ℕ) : {m : ℕ} → Stack m → ℤ
  | _, .base w => (first j w).norm
  | _, .put w y t => (first j w).norm + Second.norm y + value j t

def rows (j : ℕ) : {m : ℕ} → Stack m → Prop
  | _, .base w => (first j w).nn ∧ 16 ≤ traceA (first j w)
  | _, .put w y t => rows j t ∧ (first j w).nn ∧ y.nn ∧
      8*X j t ≤ traceA (first j w) ∧ |traceA (first j w) - traceB y| ≤ prev j t

theorem bounds {j : ℕ} {s : Stack m} (hs : s.rows j) :
    16 ≤ s.prev j ∧ s.prev j ≤ s.X j := by
  induction s with
  | base w => exact ⟨hs.2,le_rfl⟩
  | put w y t ih =>
    obtain ⟨ha,hb⟩ := ih hs.1
    have hc := hs.2.2.2.1
    change 16 ≤ X j t ∧ X j t ≤ traceA (first j w)
    omega

theorem price {j : ℕ} {s : Stack m} (hs : s.rows j) :
    2*(m:ℤ)+1 ≤ s.value j := by
  induction s with
  | base w =>
    obtain ⟨hn,ht⟩ := hs
    have ne : (first j w).a+(first j w).b+(first j w).c ≠ 0 := by
      simp only [Trip.nn,traceA] at hn ht
      omega
    simpa only [value,Nat.cast_zero,mul_zero,zero_add] using (classify _ hn ne).1
  | @put k w y t ih =>
    obtain ⟨hr,hx,hy,hg,he⟩ := hs
    obtain ⟨hp,hp'⟩ := bounds hr
    have hx' : (first j w).a+(first j w).b+(first j w).c ≠ 0 := by
      simp only [nn,traceA] at hx hg
      omega
    have hy' : y.a+y.b+y.c ≠ 0 := by
      rw [abs_le] at he
      simp only [nn,traceB] at hy he
      omega
    have hl := (classify _ hx hx').1
    have hu := (Second.classify _ hy hy').1
    have ht := ih hr
    rw [value,Nat.cast_succ]
    omega

theorem exact_put {j : ℕ} {t : Stack m} {w y : Trip}
    (hs : (put w y t).rows j) (hc : (put w y t).value j = 2*((m+1:ℕ):ℤ)+1) :
    t.value j = 2*(m:ℤ)+1 ∧
    ∃ n k, first j w = power n ∧ y = Second.power k ∧ period j ∣ n := by
  obtain ⟨hr,hx,hy,hg,he⟩ := hs
  obtain ⟨hp,hp'⟩ := bounds hr
  have hx' : (first j w).a+(first j w).b+(first j w).c ≠ 0 := by
    simp only [nn,traceA] at hx hg
    omega
  have hy' : y.a+y.b+y.c ≠ 0 := by
    rw [abs_le] at he
    simp only [nn,traceB] at hy he
    omega
  obtain ⟨hl,h₁⟩ := classify _ hx hx'
  obtain ⟨hu,h₂⟩ := Second.classify _ hy hy'
  have ht := price hr
  rw [value,Nat.cast_succ] at hc
  obtain ⟨n,en⟩ := h₁ (by omega)
  obtain ⟨k,ek⟩ := h₂ (by omega)
  exact ⟨by omega,n,k,en,ek,(realized j n).mp ⟨w,en⟩⟩

end Stack

end CubicMin.Height
