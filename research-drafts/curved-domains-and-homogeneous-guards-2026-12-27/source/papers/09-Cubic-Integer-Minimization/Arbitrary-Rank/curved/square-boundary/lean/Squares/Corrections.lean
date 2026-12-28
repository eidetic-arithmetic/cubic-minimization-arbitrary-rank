import Squares.Column

/-!
For the constant price r(x), solve A p + (B+xD) z = r, A z = 0.
The correction z has degree at most two and p has degree at most three.
These degrees hold without assuming that either form is invertible.
-/
noncomputable section
namespace Squares.One.Pencil
open Polynomial

variable {I : Type} [Fintype I] [DecidableEq I] {P : Pencil (I → ℚ)}
  {s : ℤ[X]} (h : P.Safe s)
include h

theorem Safe.mixed {u v : I → ℚ} (hu : P.A u = 0) (hv : P.A v = 0) : P.D u v = 0 := by
  have e := h.varying (v := u+v) (by rw [map_add,hu,hv,zero_add])
  simp only [map_add,LinearMap.add_apply,P.sd v u,h.varying hu,h.varying hv] at e
  linarith only [e]

theorem Safe.transfer {z : I → ℚ} (hz : P.A z = 0) : ∃ p, P.A p = P.D z :=
  P.sa.solve (fun _ v => h.mixed hz v)

theorem Safe.constant_prices {v : I → ℚ} (hv : P.A v = 0) (hb : P.B v v = 0) :
    P.r₀ v = 0 ∧ P.r₁ v = 0 ∧ P.r₂ v = 0 := by
  have h₀ := (h.common hv hb 0).2.2
  have h₁ := (h.common hv hb 1).2.2
  have h₂ := (h.common hv hb (-1)).2.2
  simp only [r,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,Int.cast_neg,
    Int.cast_one,Int.cast_zero] at h₀ h₁ h₂
  exact ⟨by linarith only [h₀],by linarith only [h₁,h₂],by linarith only [h₀,h₁,h₂]⟩

theorem Safe.corrections :
    ∃ z p : ℤ → I → ℚ, PolySeq 2 z ∧ PolySeq 3 p ∧
      ∀ x, P.A (z x) = 0 ∧ P.A (p x) + P.base x (z x) = P.r x := by
  obtain ⟨z₀,p₀,ha,hp⟩ := P.sa.solve_pair P.sb (l := P.r₀)
    (fun _ hv hb => (h.constant_prices hv hb).1)
  obtain ⟨z₁,p₁,hb,hq⟩ := P.sa.solve_pair P.sb (l := P.r₁)
    (fun _ hv hb => (h.constant_prices hv hb).2.1)
  obtain ⟨z₂,p₂,hc,hr⟩ := P.sa.solve_pair P.sb (l := P.r₂)
    (fun _ hv hb => (h.constant_prices hv hb).2.2)
  obtain ⟨y₀,hy₀⟩ := h.transfer ha
  obtain ⟨y₁,hy₁⟩ := h.transfer hb
  obtain ⟨y₂,hy₂⟩ := h.transfer hc
  refine ⟨_,_,PolySeq.quadratic z₀ z₁ z₂,
    (PolySeq.const p₀).add (PolySeq.quadratic (p₁-y₀) (p₂-y₁) (-y₂)).mulX,?_⟩
  intro x
  constructor
  · simp [ha,hb,hc]
  apply LinearMap.ext
  intro v
  simp only [base,r,← hp,← hq,← hr,map_add,map_sub,map_neg,map_smul,hy₀,hy₁,hy₂,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.neg_apply,smul_eq_mul]
  ring

omit h [Fintype I] [DecidableEq I] in
theorem base_order {m n : ℕ} {u v : ℤ → I → ℚ} (hu : PolySeq m u) (hv : PolySeq n v) :
    PolySeq (m+n+1) (fun x => P.base x (u x) (v x)) := by
  have hg := ((hu.pair hv P.B).mono (Nat.le_succ _)).add (hu.pair hv P.D).mulX
  simpa only [base,LinearMap.add_apply,LinearMap.smul_apply] using hg

omit h in
theorem margin_order (P : Pencil (I → ℚ)) : PolySeq 1
    (fun x : ℤ => (tr P.B + (x : ℚ)*tr P.D)/4) := by
  have h := (PolySeq.affine (tr P.B) (tr P.D)).scale (1/4)
  simp only [smul_eq_mul] at h
  convert h using 1
  funext
  ring

end Squares.One.Pencil
