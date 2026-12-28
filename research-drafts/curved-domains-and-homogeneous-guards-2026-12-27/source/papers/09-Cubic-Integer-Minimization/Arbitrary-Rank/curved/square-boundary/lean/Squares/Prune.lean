import Squares.Substitute

/-!
Null columns with zero polynomial price can be deleted on every fibre,
including the exceptional parameters of the positive-tail assumption.
-/
noncomputable section
namespace Squares.One
open Polynomial

variable {I K : Type} [Fintype I] [Fintype K]

def NoDrift (H : Matrix K K ℤ[X]) (b : K → ℤ[X]) :=
  ∀ v, pair H v v = 0 → plin b v = 0

theorem sum_live (p : I → Prop) [DecidablePred p] (f : I → ℤ)
    (hf : ∀ i, ¬p i → f i = 0) : ∑ i, f i = ∑ i : Subtype p, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬p i}))
    (fun i _ => hf i i.property),add_zero]

theorem cost_prune (p : I → Prop) [DecidablePred p] (G : Matrix I I ℤ[X])
    (b : I → ℤ[X]) (d x : ℤ) (z : I → ℤ)
    (hg : ∀ i, ¬p i → ∀ j, G i j = 0 ∧ G j i = 0) (hb : ∀ i, ¬p i → b i = 0) :
    cost G b d x z = cost (G.submatrix (Subtype.val : Subtype p → I)
      (Subtype.val : Subtype p → I)) (fun i => b i) d x (fun i => z i) := by
  unfold cost
  congr 2
  · rw [sum_live p _ (fun i hi => Finset.sum_eq_zero
      fun j _ => by simp [(hg i hi j).1])]
    apply Finset.sum_congr rfl
    intro i _
    exact sum_live p _ (fun j hj => by simp [(hg j hj i).2])
  · exact sum_live p _ (fun i hi => by simp [hb i hi])

theorem grid_prune {H : Matrix K K ℤ[X]} {b : K → ℤ[X]} (hs : ∀ i j, H i j = H j i)
    (hp : PositiveTail H) (hn : NoDrift H b)
    (v : I → K → ℤ[X]) (p : I → Prop) [DecidablePred p]
    (h0 : ∀ i, ¬p i → pair H (v i) (v i) = 0)
    (d x : ℤ) (r : K → ℤ) (y : I → ℤ) :
    cost H b d x (atGrid r v x y) =
      cost H b d x (atGrid r (fun i : Subtype p => v i) x (fun i => y i)) := by
  rw [grid_cost hs,grid_cost hs]
  congr 1
  apply cost_prune p
  · intro i hi j
    have h := radical hs hp (h0 i hi) (v j)
    exact ⟨h,(pair_comm hs _ _).trans h⟩
  · intro i hi
    rw [translated,pair_comm hs,radical hs hp (h0 i hi),hn _ (h0 i hi),mul_zero,add_zero]

end Squares.One
