import Squares.Relax

/-!
Test v=t·w on a single vertical column. Its cubic leading term determines
the first shear on the whole space, even with zero or singular height form.
-/
noncomputable section
namespace Squares.One.Pencil
open Polynomial Filter Set

variable {I : Type} [Fintype I] [DecidableEq I] {P : Pencil (I → ℚ)}
  {d : Price (I → ℚ)} {s : ℤ[X]} {x : ℤ} {F : Sheet I}

theorem Lower.vertical (h : P.Lower (Sheet.column s x) d) :
    ∃ m : ℚ, ∀ t ≥ eval x s, ∀ v, m ≤ P.raw d x t v + P.margin x t := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,fun t ht v => hm x t ⟨ht,rfl⟩ v⟩

theorem Lower.top (h : P.Lower (Sheet.column s x) d) (v : I → ℚ) :
    0 ≤ P.A v v + 2*d v + P.a := by
  obtain ⟨m,hm⟩ := h.vertical
  apply third_sign (b := P.b x + 2*P.l x v + P.base x v v)
    (c := P.q x + 2*P.r x v + tr P.A/4)
    (d := P.c x - m + (tr P.B + (x : ℚ)*tr P.D)/4)
  filter_upwards [eventually_ge_atTop (eval x s)] with t ht
  have h := hm t ht ((t : ℚ) • v)
  simp only [raw_eq,margin,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  linarith only [h]

theorem Lower.center (h : P.Lower (Sheet.column s x) d) :
    ∃ p, P.A p = d ∧ 0 ≤ P.a - P.A p p ∧ Form.Nonneg P.A := by
  obtain ⟨ha,hk⟩ := Form.of_lower h.top
  obtain ⟨p,hp⟩ := P.sa.solve (l := d) fun v hv => hk v (by rw [hv]; rfl)
  refine ⟨p,hp,?_,ha⟩
  have e := h.top (-p)
  simp only [← hp,map_neg,LinearMap.neg_apply] at e
  linarith only [e]

structure Safe (P : Pencil (I → ℚ)) (s : ℤ[X]) : Prop where
  height : Form.Nonneg P.A
  cube : 0 ≤ P.a
  graph : P.Lower (Sheet.graph s) 0
  columns : ∀ x, P.Lower (Sheet.column s x) 0

theorem Grid.normalize (g : P.Grid F d 0) (he : ¬ F.Escapes (Sheet.epi s)) :
    ∃ (N : Pencil (I → ℚ)) (p : I → ℚ), N.Grid F 0 p ∧ N.Safe s := by
  obtain ⟨p,hp,ha,hA⟩ := (g.columns he 0).center
  have g' := g.shear hp
  exact ⟨_,p,g',hA,ha,g'.graph he,g'.columns he⟩

variable (h : P.Safe s)
include h

theorem Safe.fibre (x t : ℤ) (ht : eval x s ≤ t) :
    Form.Nonneg (P.H x t) ∧ ∀ v, P.H x t v v = 0 → P.price 0 x t v = 0 := by
  obtain ⟨m,hm⟩ := (h.columns x).vertical
  apply Form.of_lower (c := P.scalar x t + P.margin x t - m)
  intro v
  have low := hm t ht v
  unfold raw at low
  linarith only [low]

theorem Safe.varying {v : I → ℚ} (hv : P.A v = 0) : P.D v v = 0 := by
  apply affine_nonneg (c := P.B v v)
  intro x
  have low := (h.fibre x (eval x s) le_rfl).1 v
  simp only [H,base,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hv,
    LinearMap.zero_apply] at low
  linarith only [low]

theorem Safe.common {v : I → ℚ} (hv : P.A v = 0) (hB : P.B v v = 0) (x : ℤ) :
    P.base x v = 0 ∧ P.l x v = 0 ∧ P.r x v = 0 := by
  have null (t : ℤ) : P.H x t v v = 0 := by
    simp [H,base,hv,hB,h.varying hv]
  let a := eval x s
  have hz := (P.sym x a).null (h.fibre x a le_rfl).1 (null a)
  have he := (h.fibre x a le_rfl).2 v (null a)
  have he' := (h.fibre x (a+1) (by unfold a; omega)).2 v (null _)
  simp only [H,LinearMap.add_apply,LinearMap.smul_apply,hv,smul_zero,zero_add] at hz
  simp only [price,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply,
    Int.cast_add,Int.cast_one] at he he'
  have hl : P.l x v = 0 := by linarith only [he,he']
  exact ⟨hz,hl,by simpa [hl] using he⟩

end Squares.One.Pencil
