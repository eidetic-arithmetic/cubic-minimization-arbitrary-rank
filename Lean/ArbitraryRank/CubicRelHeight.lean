import CubicRelRoot
import CubicRelWord

/-! All intermediate values along a relation become algebraic integers of bounded house, independently of the length of the path. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois
open Polynomial


variable {ι : Type} [Fintype ι] {D d R : ℕ} {v : ι → K} {z : ι → ℤ} {f : ℕ → ℤ}

structure Roots (D d : ℕ) (f : ℕ → ℤ) (v : ι → K) : Prop where
  pos : 0 < D
  nz : ∀ i, v i ≠ 0
  root : ∀ i, aeval (D * v i) (relationPoly d f) = 0

def house (D d n : ℕ) (f : ℕ → ℤ) := (D + mass d f)^n

omit [Fintype ι] in
theorem house_pos (hD : 0 < D) (d n f) : 0 < house D d n f := by
  unfold house
  exact Nat.pow_pos (by omega)

theorem whole (h : Roots D d f v) (hR : 0 < R) (hz : word v z = 1) (k : ℕ) :
    IsIntegral ℤ (scaled D v (walk R z k)) := by
  apply IsIntegral.of_pow hR
  rw [scaled_pow hR h.nz hz]
  exact IsIntegral.prod _ (fun i _ =>
    ((isIntegral_natCast D).pow _).mul ((integral (h.root i)).pow _))

theorem house_le (h : Roots D d f v) (hR : 0 < R) (hz : word v z = 1) (k : ℕ) (g : G) :
    ‖embed (g (scaled D v (walk R z k)))‖ ≤ (house D d (Fintype.card ι) f : ℝ) := by
  apply le_of_pow_le_pow_left₀ hR.ne' (Nat.cast_nonneg _)
  rw [← norm_pow,← map_pow,← map_pow,scaled_pow hR h.nz hz,map_prod,map_prod,norm_prod,
    house,Nat.cast_pow,← Finset.card_univ,← Finset.prod_const,← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,norm_mul,norm_pow,norm_pow,
    map_natCast,map_natCast,Complex.norm_natCast]
  have hu : (D : ℝ) ≤ ↑(D+mass d f) := by exact_mod_cast Nat.le_add_right D (mass d f)
  have hv := cauchy h.pos (root_g (h.root i) g)
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hu _)
    (pow_le_pow_left₀ (norm_nonneg _) hv _) (by positivity) (by positivity)).trans ?_
  rw [← pow_add,Nat.sub_add_cancel (rem_lt hR z k i).le]

#print axioms whole
#print axioms house_le
end CubicMin.Machine.Relation
