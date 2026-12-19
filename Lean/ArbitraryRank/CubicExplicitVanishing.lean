import CubicExplicitApply
import CubicExplicitPivot

/-! For a zero sum omit the largest reading at each place. An exceptional equation now uses strictly fewer terms. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical



open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

theorem raw_zero {x : Option ι → K} (hn : ∀ i, x i ≠ 0) (hs : ∑ i, x i = 0)
    (T : Finset (FinitePlace K)) (hu : ∀ i, UnitAt T (x i))
    (p : InfinitePlace K → Option ι) (q : FinitePlace K → Option ι)
    (hp : ∀ v : InfinitePlace K, normAt v.val x = v (x (p v)))
    (hq : ∀ v : FinitePlace K, normAt v.val x = v (x (q v))) :
    raw T marks (pick ∘ p) (pick ∘ q) (x ∘ some) = (mulHeight x)⁻¹ := by
  rw [raw]
  have h1 (v : InfinitePlace K) := omit_max v.val x hn hs (hp v)
  have h2 (v : FinitePlace K) := omit_max v.val x hn hs (hq v)
  change (∏ w : InfinitePlace K, (∏ i, w.val (marks (pick (p w) i) ⬝ᵥ x ∘ some))^w.mult) *
    (∏ v ∈ T, ∏ i, v.val (marks (pick (q v) i) ⬝ᵥ x ∘ some)) = _
  simp only [h1,h2,div_pow,Finset.prod_div_distrib]
  rw [div_mul_div_comm]
  change ((∏ w : InfinitePlace K, (∏ i, w (x i))^w.mult) *
    (∏ v ∈ T, ∏ i, v (x i))) / localSize T x = _
  have hx : x ≠ 0 := fun e => hn none (congrFun e none)
  rw [unit_product T x hn hu,on_units T hx hu,one_div]

theorem zero_cut (A : EffectiveSubspace.Statement) {b : ℕ} (h : Data K b)
    (hc : card ι + 1 ≤ b) (h₂ : 2 ≤ card ι) {T : Finset (FinitePlace K)} (ht : price T ≤ b)
    (x : Option ι → K) (hn : ∀ i, x i ≠ 0) (hs : ∑ i, x i = 0)
    (hu : ∀ i, UnitAt T (x i)) :
    logHeight (x ∘ some) ≤ cut b ∨ ∃ y : ι → K, y ≠ 0 ∧ y ⬝ᵥ (x ∘ some) = 0 ∧
      logHeight y ≤ cut b := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  choose p hp using fun w : InfinitePlace K => pivot_max w.val x
  choose q hq using fun v : FinitePlace K => pivot_max v.val x
  have hx : x ∘ some ≠ 0 := fun e => hn _ (congrFun e (Classical.arbitrary _))
  apply apply_bound A h (n := 0) (Nat.zero_le _) (by omega) (by simpa using hc) h₂ marks
    (fun i => (marks_height i).trans_le (Nat.cast_nonneg _)) T ht
    (pick ∘ p) (pick ∘ q) (fun w => marks_li _) (fun v _ => marks_li _) _ hx
  apply normalized T _ (on_units T hx fun i => hu _).symm.le
  rw [raw_zero hn hs T hu p q hp hq]
  simp only [Nat.cast_zero,zero_add,div_one,neg_mul,one_mul,Real.exp_neg,
    logHeight_eq_log_mulHeight,Real.exp_log (mulHeight_pos _)]
  exact (inv_le_inv₀ (mulHeight_pos _) (mulHeight_pos _)).mpr (mulHeight_comp_le some x)

#print axioms zero_cut
end CubicMin.Explicit
