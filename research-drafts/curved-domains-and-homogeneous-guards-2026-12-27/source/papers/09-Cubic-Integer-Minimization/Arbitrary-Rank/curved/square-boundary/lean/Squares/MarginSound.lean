import Squares.RoundBudget

/-!
To test an actual height t, choose denominator d*t and numerator d*v+Z.
Then the upper argument is exactly the original point. The lower argument
is rational and can be rounded using the graph bound.
-/

namespace Squares.One.Search
open Polynomial Sheet Family Cubic

variable {I : Type} [Fintype I] {F : Sheet I} {P : Pencil (I → ℚ)}
  {l : Price (I → ℚ)} {d : ℤ}

def target (d t : ℤ) (Z v : I → ℤ) := extend (d*t) (fun i => d*v i + Z i)

theorem target_cost (g : P.Grid F l 0) (x t d : ℤ) (Z v : I → ℤ) :
    (mobile F x d Z (target d t Z v) t : ℚ) =
      2*((d:ℚ)*(d*t))^2*F.val (x,t) v := by
  have e : castGrid (numerator d t Z (target d t Z v)) =
      ((d*(d*t):ℤ):ℚ) • castGrid v := by
    funext i
    simp [castGrid,numerator,target,extend]
    ring
  unfold mobile
  rw [show target d t Z v none = d*t from rfl,polar_frac g x t (d*(d*t)) _ _ e,← g x t v,smul_zero,zero_add]
  push_cast
  rfl

theorem below_cost (g : P.Grid F l 0) (x y t d : ℤ) (Z v : I → ℤ)
    (hd : 0 < d) (ht : 0 < t) :
    ∃ w, (mobile F x d Z (target d t Z v) y : ℚ) =
      2*((d:ℚ)*(d*t))^2*P.raw l x y w := by
  let u := numerator d y Z (target d t Z v)
  let b : ℤ := d*(d*t)
  have hb : (b:ℚ) ≠ 0 := by unfold b; positivity
  let w := ((b:ℚ)⁻¹) • castGrid u
  have e : castGrid u = (b:ℚ) • w := (smul_inv_smul₀ hb _).symm
  refine ⟨w,?_⟩
  have a := polar_frac g x y b u w e
  rw [show (b:ℚ) = (d:ℚ)*(d*t) by unfold b; push_cast; rfl] at a
  exact a

variable [DecidableEq I]

theorem cross_cost (g : P.Grid F l 0) (x y t : ℤ) (Z v : I → ℤ)
    (hd : 0 < d) (ht : 0 < t)
    (e : 0 ≤ gap F x y d Z (target d t Z v) (t-y)) :
    ∃ w, (t:ℚ)^2*(P.raw l x y w + (t-(y:ℚ))*reserve F x y) ≤ (y:ℚ)^2*F.val (x,t) v := by
  obtain ⟨w,hw⟩ := below_cost g x y t d Z v hd ht
  have h : (0:ℚ) ≤ gap F x y d Z (target d t Z v) (t-y) := by exact_mod_cast e
  unfold gap at h
  rw [add_sub_cancel] at h
  push_cast at h
  rw [target_cost g,hw,show target d t Z v none = d*t from rfl,Int.cast_mul] at h
  refine ⟨w,?_⟩
  apply (mul_le_mul_iff_right₀ (show 0 < 2*((d:ℚ)*(d*t))^2 by positivity)).mp
  linarith only [h]

namespace Cost
variable (G : Input I) (h : Core G.base) {strict : Bool} {s : ℤ[X]}
  {Z : I → Curve} {x : ℤ}

include h in
theorem margin_moves (base : ∀ a ∈ Sheet.graph s, ∀ v, 0 ≤ (sheet h).val a v)
    (hd : 0 < d) (a : MarginTest (sheet h) s d Z x) :
    Moves strict (sheet h) s 1 x := by
  obtain ⟨P,l,g⟩ := h.grid
  intro t ht v
  have band : (x,eval x s) ∈ Sheet.band s 1 :=
    (mem_band _).mpr ⟨le_rfl,by omega⟩
  rcases ht.eq_or_lt with rfl|lt
  · exact ⟨_,v,0,band,le_rfl,by simp,by simp⟩
  have ge := sub_nonneg.mpr lt.le
  have b := G.gap_nonneg h a (target d t (atVec Z x) v) _ ge
  obtain ⟨z,hz⟩ := cross_cost g x _ t (atVec Z x) v hd (a.1.trans lt) b
  obtain ⟨w,hw⟩ := pay_height g base x t a.1 lt v z hz
  refine ⟨_,w,_,band,ge,by omega,?_⟩
  cases strict <;> simp only [toll,Bool.false_eq_true,↓reduceIte,zero_mul,one_mul] <;> omega

end Cost
end Squares.One.Search
