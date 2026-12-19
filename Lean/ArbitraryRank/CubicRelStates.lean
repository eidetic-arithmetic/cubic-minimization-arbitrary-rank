import CubicRelGap
import CubicRelCell

/-! A finite collection of path labels recognizes shorter multiplicative relations. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois



variable {ι : Type} [Fintype ι] {D d R : ℕ} {x : ι → ℝ*} {z : ι → ℤ} {f : ℕ → ℤ}

def width (D d n : ℕ) (f : ℕ → ℤ) := house D d n f * scale D d n f + 1

theorem labels (hD : 0 < D) (hx : ∀ i, 0 < x i)
    (hc : ∀ i, Alg (x i)) (he : ∀ i, Equation D d f (x i))
    (hR : 0 < R) (hz : word x z = 1) :
    ∃ p : ℕ → Fin (width D d (Fintype.card ι) f), ∀ k l : ℕ, p k = p l →
      word x (walk R z l - walk R z k) = 1 := by
  choose v hv using fun i => exists_right (hc i)
  have hr : Roots D d f v :=
    ⟨hD,fun i => mt (hv i).zero_iff.mpr (hx i).ne',
      fun i => (relate_equation (hv i)).mp (he i)⟩
  have hu := ((word_rel hv z).iff Corresponds.one).mp hz
  let y (k : ℕ) := scaled D v (walk R z k)
  let T := scale D d (Fintype.card ι) f
  have hy (k : ℕ) : ‖embed (y k)‖ ≤ (house D d (Fintype.card ι) f : ℝ) :=
    house_le hr hR hu k 1
  have ht (k : ℕ) : realC ‖embed (y k)‖ = embed (y k) :=
    (norm_eq (scaled_rel hv _ _) (scaled_pos hx hD _)).2
  refine ⟨fun k => ⟨index T (y k),index_lt (hy k) T⟩,fun k l hkl => ?_⟩
  have ha : y k = y l := by
    by_contra hn
    exact (index_close (ht k) (ht l) (T := T) (congrArg Fin.val hkl)).not_ge
      (gap hr hR hu k l hn)
  have hb := ((scaled_rel hv (walk R z k) D).iff (scaled_rel hv (walk R z l) D)).mpr ha
  rw [scaled,scaled,word_neg,word_neg] at hb
  exact word_sub (fun i => (hx i).ne') _ _ (inv_injective
    (mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD.ne')) hb.symm))

#print axioms labels
end CubicMin.Machine.Relation
