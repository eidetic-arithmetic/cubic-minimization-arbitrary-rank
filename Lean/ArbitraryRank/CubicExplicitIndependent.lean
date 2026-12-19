import CubicExplicitRigid

/-! Complete one nonzero algebraic row to a square system. The product test then excludes an exact relation on any generic integral projection. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers Filter Pivot
open Fintype (card)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {D : Dialect} {x : Space ι} {u : ℕ → Space ι}


theorem complete_row {l : Form ι} (hl : AlgL l) {j : ι} (hj : l (unitV j) ≠ 0) :
    ∃ P : Op ι, AlgMap P ∧ Function.Bijective P ∧ ∀ v, P v j = l v := by
  let P : Op ι := LinearMap.pi fun i => if i = j then l else coord i
  have hp : AlgMap P := by
    intro v hv i
    change Alg ((if i = j then l else coord i) v)
    split
    · exact hl hv
    exact hv _
  have e (v) : P v j = l v := by simp [P]
  have h₀ {v : Space ι} (he : P v = 0) : v = 0 := by
    have hs (i) (hi : i ≠ j) : v i = 0 := by simpa [P,hi] using congrFun he i
    have ht : l v = 0 := (e v).symm.trans (congrFun he j)
    rw [Form.expand,Finset.sum_eq_single j (fun i _ hi => by rw [hs i hi,zero_mul])
      (fun h => (h (Finset.mem_univ _)).elim)] at ht
    exact funext fun i => if he' : i = j then he' ▸ (mul_eq_zero.mp ht).resolve_right hj else hs i he'
  have hi : Function.Injective P := fun _ _ he =>
    sub_eq_zero.mp (h₀ (by rw [map_sub,he,sub_self]))
  exact ⟨P,hp,⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,e⟩

theorem Passes.independent (h : Passes D x) {U : MapV ι κ} (hi : ZMap U)
    (hg : Generic (U x)) {l : Form κ} (hl : AlgL l) (he : l (U x) = 0) : l = 0 := by
  have hall (i) : l (unitV i) = 0 := by
    by_contra hn
    obtain ⟨P,hp,hb,ht⟩ := complete_row hl hn
    exact h.nonzero hi hg hp hb (Finset.prod_eq_zero (Finset.mem_univ i) ((ht _).trans he))
  exact LinearMap.ext fun v => by rw [Form.expand];simp [hall]

theorem adj_zed {E : MapV κ ι} (h : ZMap E) : ZMap (adj E) :=
  fun _ hv i => (dot_integral (h (unitV_zed i))).eval hv

theorem adj_eq (E : MapV κ ι) (y : Form ι) :
    adj E (Pivot.entries y) = Pivot.entries (y.comp E) :=
  funext (adj_form E y)

theorem dual_free {y : Form ι} {Q : MapV ι κ} {E : MapV κ ι}
    (h : Passes D (Pivot.entries y)) (c : Coordinates y Q E)
    {v : Space κ} (hv : AlgV v) (he : (y.comp E) v = 0) : v = 0 := by
  have hg := generic_of_independent c.dual
  have hl : AlgL (dot v) := by
    intro z hz
    rw [dot_apply]
    exact Alg.sum fun i _ => (hv i).mul (hz i)
  rw [← adj_eq] at hg
  have hs := h.independent (adj_zed c.lift) hg hl (by rw [adj_eq,pairing,he])
  exact funext fun i => (dot_unit v i).symm.trans (DFunLike.congr_fun hs _)

#print axioms Passes.independent
#print axioms dual_free
end CubicMin.Explicit
