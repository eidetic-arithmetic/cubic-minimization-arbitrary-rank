import Squares.Lift
import Mathlib.Data.Rat.Floor

/-!
Every nearest lattice point has its maximal-degree coordinate within a
fixed finite list of offsets from the floor of the rational centre. The
threshold is independent of the centre.
-/
noncomputable section
namespace Squares.One
open Polynomial Matrix Filter

theorem offset_bound {r : ℚ} {z B : ℤ} (hb : 0 < B) (h : 4*((z : ℚ)-r)^2 < B) :
    |z - ⌊r⌋| ≤ B := by
  have h1 : (1 : ℚ) ≤ B := by exact_mod_cast (show 1 ≤ B from hb)
  have h2 : ((z : ℚ)-r)^2 < (B : ℚ)^2 := by nlinarith
  have hab := sq_lt_sq.mp h2
  rw [abs_of_pos (by exact_mod_cast hb : (0 : ℚ) < B),abs_lt] at hab
  have lo := Int.floor_le r
  have hi := Int.lt_floor_add_one r
  apply abs_le.mpr
  constructor
  · have ha : -(B : ℚ) ≤ (z : ℚ) - ⌊r⌋ := by nlinarith
    exact_mod_cast ha
  · have ha : (z : ℚ) - ⌊r⌋ < (B : ℚ) + 1 := by nlinarith
    have : z - ⌊r⌋ < B+1 := by exact_mod_cast ha
    omega

theorem int_fraction {a b B : ℤ} (h : |a| < B * |b|) :
    b ≠ 0 ∧ (a : ℚ) / b < B := by
  have hb : b ≠ 0 := by rintro rfl; simp at h; exact (abs_nonneg _).not_gt h
  refine ⟨hb,lt_of_le_of_lt (le_abs_self _) ?_⟩
  rw [abs_div,div_lt_iff₀ (abs_pos.mpr (by exact_mod_cast hb))]
  exact_mod_cast h

variable {I : Type} [Fintype I] [DecidableEq I] {G : Matrix I I ℤ[X]}

def radiusCap (G : Matrix I I ℤ[X]) (i : I) :=
  cap ((∑ k, G k k) * G.adjugate i i) G.det

theorem Active.ratio (h : Active G) (i : I)
    (hi : ∀ k, (G k k).natDegree ≤ (G i i).natDegree) :
    ∀ᶠ x in atTop, eval x G.det ≠ 0 ∧
      (∑ k, atQ G x k k) * dual G x i i < (radiusCap G i : ℚ) := by
  apply (h.bound i hi).mono
  intro x hx
  simpa only [Int.cast_sum,Int.cast_mul,atQ,dual,radiusCap,mul_div_assoc] using int_fraction hx

def Nearest (A : I → I → ℚ) (c : I → ℚ) (z : I → ℤ) :=
  ∀ w : I → ℤ, bil A (fun k => (z k : ℚ)-c k) (fun k => (z k : ℚ)-c k) ≤
    bil A (fun k => (w k : ℚ)-c k) (fun k => (w k : ℚ)-c k)

theorem Active.window (h : Active G) (hs : ∀ i j, G i j = G j i) (hp : PositiveTail G)
    (i : I) (hi : ∀ k, (G k k).natDegree ≤ (G i i).natDegree) :
    ∀ᶠ x in atTop, ∀ c z, Nearest (atQ G x) c z → |z i - ⌊c i⌋| ≤ radiusCap G i := by
  filter_upwards [h.ratio i hi,hp.psd] with x hx px
  intro c z hz
  have s : ∀ j k, atQ G x j k = atQ G x k j := by
    intro j k
    unfold atQ
    rw [hs j k]
  have d := nearest_bound s px (dual_id G x hx.1 i) c z hz
  exact offset_bound (cap_pos _ _) (d.trans_lt hx.2)

end Squares.One
