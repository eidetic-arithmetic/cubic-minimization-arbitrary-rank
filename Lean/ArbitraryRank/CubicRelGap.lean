import CubicRelOrbit
import CubicRelHeight

/-! No two distinct intermediate values in a single row are closer than the stated inverse integer. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois



variable {ι : Type} [Fintype ι] {D d R : ℕ} {v : ι → K} {z : ι → ℤ} {f : ℕ → ℤ}

def scale (D d n : ℕ) (f : ℕ → ℤ) := (2 * house D d n f)^((d+1)^n)
theorem scale_pos (hD : 0 < D) (d n f) : 0 < scale D d n f :=
  Nat.pow_pos (Nat.mul_pos (by decide) (house_pos hD d n f))

theorem same (h : Roots D d f v) (g t : G) (he : ∀ i, g (D * v i) = t (D * v i))
    (x : ι → ℤ) : g (scaled D v x) = t (scaled D v x) := by
  have ht (i : ι) : g (v i) = t (v i) := by
    have hi := he i
    rw [map_mul,map_mul,map_natCast,map_natCast] at hi
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.pos.ne') hi
  simp only [scaled,word,map_mul,map_pow,map_natCast,map_prod,map_zpow₀,ht]

theorem gap (h : Roots D d f v) (hR : 0 < R) (hz : word v z = 1) (k l : ℕ)
    (hne : scaled D v (walk R z k) ≠ scaled D v (walk R z l)) :
    1 ≤ ‖embed (scaled D v (walk R z k) - scaled D v (walk R z l))‖ *
      (scale D d (Fintype.card ι) f : ℝ) := by
  let H := house D d (Fintype.card ι) f
  have hp : 1 ≤ (H : ℝ) := by exact_mod_cast house_pos h.pos d (Fintype.card ι) f
  rw [scale,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  refine separate ((whole h hR hz k).sub (whole h hR hz l)) (sub_ne_zero.mpr hne)
    (show (1 : ℝ) ≤ 2 * H by linarith) (expression_bound _ h.root ?_) ?_
  · intro g t he
    rw [map_sub,map_sub,same h g t he,same h g t he]
  · intro g
    rw [map_sub,map_sub,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (house_le h hR hz k g) (house_le h hR hz l g))

#print axioms same
#print axioms gap
end CubicMin.Machine.Relation
