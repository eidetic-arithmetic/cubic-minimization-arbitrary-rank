import Squares.ZeroShift

/-!
The derivative estimate follows from a test point on the graph. This includes
exact cancellation of the leading quartic and needs no comparison of its sign.
-/
noncomputable section
namespace Squares.One.Pencil
open Polynomial Filter Set

variable {I : Type} [Fintype I] [DecidableEq I] {P : Pencil (I → ℚ)}
  {s : ℤ[X]} {z : I → ℚ} {p : ℤ → I → ℚ}

omit [Fintype I] [DecidableEq I] in
theorem Shift.remainder (h : P.Shift z p) :
    PolySeq 3 (fun x => P.val x 0 (-p x)) := by
  have hl : PolySeq 3 (fun x => P.r x (p x)) :=
    (PolySeq.quadratic P.r₀ P.r₁ P.r₂).pair h.deg LinearMap.id
  have hv := (P.c_deg.sub (hl.scale 2)).add (base_order (P := P) h.deg h.deg)
  convert hv using 1
  funext x
  simp only [val_eq,map_neg,LinearMap.neg_apply,smul_eq_mul]
  ring

theorem Shift.rising (h : P.Shift z p) (safe : P.Safe s) (hs : Tall s)
    (hb : 0 < P.lead z) :
    ∀ᶠ x in cofinite, ∀ t : ℤ, eval x s ≤ t → ∀ w, 0 <
      2*P.lead z*(t : ℚ) + P.slope x z (p x) w := by
  obtain ⟨m,hm⟩ := safe.graph
  have small := hs.term h.remainder (k := 2) (by decide) (half_pos hb)
  filter_upwards [hs.positive,P.trace_cut hs (half_pos hb) (-m),small] with x hx h₁ h₂
  intro t ht w
  let a := eval x s
  have ht' : (a : ℚ) ≤ t := by exact_mod_cast ht
  have bound : m ≤ P.val x a (0 - p x - (a : ℚ) • z) + P.margin x a :=
    hm x a rfl _
  rw [h.identity,zero_sub] at bound
  have d : 0 < 2*P.lead z*(a : ℚ) + P.slope x z (p x) 0 := by
    apply pos_of_mul_pos_left _ hx.le
    linarith only [bound,h₁,h₂]
  simp only [slope,map_zero] at d
  unfold slope
  linarith only [d,safe.height w,mul_le_mul_of_nonneg_left ht' hb.le]

end Squares.One.Pencil
