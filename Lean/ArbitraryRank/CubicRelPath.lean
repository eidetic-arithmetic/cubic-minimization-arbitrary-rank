import CubicCongruence

/-! A path from zero to z with unit steps. Two equal states split it into shorter paths, preserving binary distinguished coordinates. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois



variable {ι : Type} {z : ι → ℤ} {R k l : ℕ}

def Inside (R : ℕ) (z : ι → ℤ) : Prop := ∀ i, |z i| ≤ (R : ℤ)
def walk (R : ℕ) (z : ι → ℤ) (k : ℕ) : ι → ℤ := fun i => k * z i / (R : ℤ)

theorem dist (hR : 0 < R) (hz : Inside R z) (hkl : k ≤ l) (i : ι) :
    |walk R z l i - walk R z k i| ≤ ((l-k : ℕ) : ℤ) := by
  have hr : 0 < (R : ℤ) := by exact_mod_cast hR
  have hn : 0 ≤ (l : ℤ) - k := by omega
  have he := abs_le.mp (hz i)
  have hi := mul_le_mul_of_nonneg_left he.1 hn
  have hj := mul_le_mul_of_nonneg_left he.2 hn
  have ha : ((k : ℤ) * z i + (k - (l : ℤ)) * R) / R ≤ (l : ℤ) * z i / R :=
    Int.ediv_le_ediv hr (by linarith)
  have hb : (l : ℤ) * z i / R ≤ ((k : ℤ) * z i + (l - (k : ℤ)) * R) / R :=
    Int.ediv_le_ediv hr (by linarith)
  rw [Int.add_mul_ediv_right _ _ hr.ne'] at ha hb
  unfold walk
  rw [abs_le]
  omega

theorem ends (hR : 0 < R) (z : ι → ℤ) : walk R z 0 = 0 ∧ walk R z R = z := by
  constructor
  · ext i
    simp [walk]
  · ext i
    rw [walk,mul_comm,Int.mul_ediv_cancel _ (by omega)]

theorem split_dist (hR : 0 < R) (hz : Inside R z) (hkl : k ≤ l) (hl : l ≤ R) :
    Inside (l-k) (walk R z l - walk R z k) ∧ Inside (R-(l-k)) (z - (walk R z l - walk R z k)) := by
  refine ⟨dist hR hz hkl,fun i => ?_⟩
  have hb := dist hR hz (Nat.zero_le k) i
  have he := dist hR hz hl i
  rw [(ends hR z).1,Pi.zero_apply,abs_le] at hb
  rw [(ends hR z).2,abs_le] at he
  simp only [Pi.sub_apply,abs_le]
  omega

theorem binary (hR : 0 < R) (hkl : k ≤ l) (hl : l ≤ R) {i : ι} (hz : 0 ≤ z i) :
    0 ≤ (walk R z l - walk R z k) i ∧ 0 ≤ (z - (walk R z l - walk R z k)) i := by
  have hr : 0 < (R : ℤ) := by omega
  have mono (a b : ℕ) (hab : a ≤ b) : walk R z a i ≤ walk R z b i :=
    Int.ediv_le_ediv hr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hz)
  have ha := mono 0 k (Nat.zero_le _)
  have hb := mono k l hkl
  have hc := mono l R hl
  rw [(ends hR z).1, Pi.zero_apply] at ha
  rw [(ends hR z).2] at hc
  simp only [Pi.sub_apply]
  omega

#print axioms dist
#print axioms split_dist
#print axioms binary
end CubicMin.Machine.Relation
