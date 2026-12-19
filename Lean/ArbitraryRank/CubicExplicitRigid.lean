import CubicExplicitReindex

/-! The one-dimensional case uses ordinary discreteness. Higher-dimensional projections satisfy the product lower bound on every polynomial scale and exclude exact zeros even without a growth bound. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers Filter Pivot
open Fintype (card)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {D : Dialect} {x : Space ι} {u : ℕ → Space ι}


theorem Passes.le_inv (h : Passes D x) {U : MapV ι κ} (hi : ZMap U)
    (hg : Generic (U x)) (i : κ) : Lim (U x i)⁻¹ := by
  have he : 1 ≤ |U x i| := by
    by_contra! hn
    have hz := h.discrete (hi.row i) (Lim.one.of_abs_le hn.le)
    exact generic_coord hg i (hz.hint.small hn)
  apply Lim.one.of_abs_le
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ he

theorem Passes.low (h : Passes D x) {U : MapV ι κ} (hi : ZMap U)
    (hg : Generic (U x)) (hm : card κ ≤ 1)
    {P : MapV κ τ} (hp : AlgMap P) (he : Function.Bijective P) :
    (∏ i, P (U x) i) ≠ 0 ∧ Lim (∏ i, P (U x) i)⁻¹ := by
  obtain ⟨g⟩ := identify he
  cases isEmpty_or_nonempty κ with
  | inl ht =>
    have : IsEmpty τ := g.symm.isEmpty
    rw [Finset.prod_of_isEmpty,inv_one]
    exact ⟨one_ne_zero,Lim.one⟩
  | inr ht =>
    obtain ⟨i⟩ := ht
    have hs := Fintype.card_le_one_iff.mp hm
    have ht (j : τ) : j = g i := g.symm.injective (hs _ _)
    have hu : U x = U x i • unitV i := by
      funext j
      simp [hs j i,unitV_eq]
    have hn : P (unitV i) (g i) ≠ 0 := by
      intro e
      have h0 := he.1 (show P (unitV i) = P 0 from funext fun j =>
        by rw [ht j,e,map_zero];rfl)
      have := congrFun h0 i
      simp [unitV_eq] at this
    rw [Finset.prod_eq_single (g i) (fun j _ hj => (hj (ht j)).elim)
      (fun hn' => (hn' (Finset.mem_univ _)).elim),hu,map_smul,Pi.smul_apply,smul_eq_mul,mul_inv]
    exact ⟨mul_ne_zero (generic_coord hg i) hn,(h.le_inv hi hg i).mul
      ((hp (unitV_alg i) (g i)).std.inv.lim)⟩

theorem Passes.nonzero (h : Passes D x) {U : MapV ι κ} (hi : ZMap U)
    (hg : Generic (U x)) {P : MapV κ τ} (hp : AlgMap P) (he : Function.Bijective P) :
    (∏ i, P (U x) i) ≠ 0 := by
  by_cases hm : 2 ≤ card κ
  · intro h₀
    have hh := h.high hi hg hm hp he 0
    simp [h₀] at hh
    exact hh.not_ge zero_le_one
  exact (h.low hi hg (by omega) hp he).1

theorem Passes.rigid (h : Passes D x) {U : MapV ι κ} (hi : ZMap U)
    (hg : Generic (U x)) {P : MapV κ τ} (hp : AlgMap P) (he : Function.Bijective P)
    {T : ℝ*} (hd : Huge T) (hm : ModerateV T (U x)) : ¬Small T (∏ i, P (U x) i) := by
  by_cases hc : 2 ≤ card κ
  · intro hf
    obtain ⟨k,hk,hs⟩ := small_height hd hf (Moderate.gauge hd hm)
    cases k with
    | zero => exact hk rfl
    | succ n => exact (h.high hi hg hc hp he n).not_ge hs
  obtain ⟨hn,hl⟩ := h.low hi hg (by omega) hp he
  exact (not_small_iff hd).mpr ⟨hn,hd.slow hl⟩

#print axioms Passes.rigid
#print axioms Passes.nonzero
end CubicMin.Explicit
