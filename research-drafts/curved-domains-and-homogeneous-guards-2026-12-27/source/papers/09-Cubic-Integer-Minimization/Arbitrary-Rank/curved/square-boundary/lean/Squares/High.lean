import Squares.Compare

/-!
The comparison margin is automatic on the two tails, with one band height
enough when the adjusted cubic coefficient is positive.
-/
noncomputable section
namespace Squares.One.Pencil
open Polynomial Filter Set
variable {I : Type} [Fintype I] [DecidableEq I] {P : Pencil (I → ℚ)}
  {s : ℤ[X]} {F : Sheet I} {e : I → ℚ}

theorem trace_cut (P : Pencil (I → ℚ)) (hs : Tall s) {ε : ℚ} (he : 0 < ε) (m : ℚ) :
    ∀ᶠ x : ℤ in cofinite, m + P.margin x (eval x s : ℤ) < ε * ((eval x s : ℤ) : ℚ)^2 := by
  have h := hs.term ((P.margin_order).add (.const m)) (k := 2) (by decide) (half_pos he)
  have t := hs.term (PolySeq.const (n := 0) (tr P.A/4)) (k := 1) (by decide) (half_pos he)
  filter_upwards [h,t,hs.positive] with x hx ht hp
  unfold margin
  linarith only [hx,mul_lt_mul_of_pos_right ht hp]

omit [Fintype I] [DecidableEq I] in
theorem small_tail (hs : Tall s) (ha : 0 < P.a) {z p : ℤ → I → ℚ}
    (hz : PolySeq 2 z) (hp : PolySeq 3 p) :
    ∀ᶠ x : ℤ in cofinite, P.Small x (z x) (p x) (eval x s : ℤ) := by
  have lz : PolySeq 3 (fun x => P.l x (z x)) :=
    (PolySeq.affine P.l₀ P.l₁).pair hz LinearMap.id
  have rz : PolySeq 4 (fun x => P.r x (z x)) :=
    (PolySeq.quadratic P.r₀ P.r₁ P.r₂).pair hz LinearMap.id
  have q : PolySeq 3 (fun x => P.adjQ x (z x)) :=
    (P.q_deg.mono (show 2 ≤ 3 by decide)).sub (lz.scale 2)
  have c : PolySeq 4 (fun x => P.adjC x (z x)) :=
    (P.c_deg.mono (show 3 ≤ 4 by decide)).sub rz
  have hq := hs.dominates q (k := 2) (by decide) (show 0 < P.a/6 by positivity)
  have hc := hs.dominates c (k := 3) (by decide) (show 0 < P.a/12 by positivity)
  have hp' := hs.term (hp.pair hp P.A) (k := 4) (by decide) (show 0 < P.a/6 by positivity)
  filter_upwards [hq,hc,hp',hs.positive] with x h₁ h₂ h₃ hx
  unfold Small
  linarith only [h₃,mul_lt_mul_of_pos_right h₁ (pow_pos hx 2),mul_lt_mul_of_pos_right h₂ hx]

theorem Safe.high (h : P.Safe s) (hs : Tall s) (ha : 0 < P.a) (L : ℚ) :
    ∀ᶠ x in cofinite, ∀ t : ℤ, eval x s < t → ∀ v, L < P.val x t v := by
  obtain ⟨z,p,hz,hp,eq⟩ := h.corrections
  obtain ⟨m,hm⟩ := h.graph
  filter_upwards [small_tail hs ha hz hp,hs.positive,
    P.trace_cut hs (half_pos ha) (max 0 L - m)] with x hx hp hc
  intro t ht v
  have ge : ((eval x s : ℤ) : ℚ) + 1 ≤ t := by exact_mod_cast (show eval x s + 1 ≤ t by omega)
  apply exclude (eq x).1 (eq x).2 h.height ha hp ge hx _ v
  intro w
  have b := hm x (eval x s) rfl w
  unfold val
  linarith only [b,hc]

theorem Grid.positive (g : P.Grid F 0 e) (h : P.Safe s) (hs : Tall s) (ha : 0 < P.a) :
    F.Localizes s 1 := by
  intro m
  filter_upwards [h.high hs ha m] with x hx
  rintro ⟨t,ht,v,hv⟩
  refine ⟨t,(Sheet.mem_band s).mpr ⟨ht,?_⟩,v,hv⟩
  by_contra! bad
  have lo := hx t (by omega) ((t : ℚ) • e + castGrid v)
  rw [val,g x t v] at lo
  exact (show m < F.val (x,t) v by exact_mod_cast lo).not_ge hv

end Squares.One.Pencil
