import CubicExplicitPass

/-! Transport the fixed numerical product test through choices of bases for the rational quotient and its algebraic image. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers Filter Pivot
open Fintype (card)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {D : Dialect} {x : Space ι} {u : ℕ → Space ι}


theorem generic_reindex (hg : Generic x) (e : κ ≃ ι) : Generic (x ∘ e) := by
  let Q : MapV ι κ := LinearMap.pi fun i => coord (e i)
  have hQ : RatMap Q := fun _ h i => h (e i)
  intro l hl h v
  have hv := hg (l := l.comp Q) (fun i => hl.eval (hQ (unitV_zed i).rat)) h (v ∘ e.symm)
  have he : Q (v ∘ e.symm) = v := funext fun i => congrArg v (e.symm_apply_apply i)
  rwa [LinearMap.comp_apply,he] at hv

def rowsOf (P : MapV ι κ) (e : τ ≃ ι) (f : τ ≃ κ) (i : τ) : Space τ :=
  fun j => P (unitV (e j)) (f i)

omit [Fintype κ] in
theorem rows_eval (P : MapV ι κ) (e : τ ≃ ι) (f : τ ≃ κ) (x : Space ι) (i : τ) :
    rowsOf P e f i ⬝ᵥ (x ∘ e) = P x (f i) := by
  have he := Form.expand ((coord (f i)).comp P) x
  rw [← e.sum_comp] at he
  exact (Finset.sum_congr rfl fun j _ => mul_comm (P (unitV (e j)) (f i)) (x (e j))).trans he.symm

theorem rows_twin {P : MapV ι κ} (e : τ ≃ ι) (f : τ ≃ κ) (hp : AlgMap P)
    (ho : Function.Surjective P) :
    ∃ Q : τ → Space τ, (∀ i j, Alg (Q i j)) ∧ Twin (rowsOf P e f) Q := by
  obtain ⟨R,hR,hr⟩ := hp.section_exists
  have h (y : Space κ) : P (R y) = y := by
    obtain ⟨v,rfl⟩ := ho y
    exact hr v
  refine ⟨fun i => R (unitV (f i)) ∘ e,fun i j => hR (unitV_alg _) _,?_⟩
  intro i j
  rw [rows_eval,h]
  by_cases he : i = j <;> simp [unitV_eq,he]

theorem Passes.high (h : Passes D x) {U : MapV ι κ} (hi : ZMap U)
    (hg : Generic (U x)) (hm : 2 ≤ card κ)
    {P : MapV κ τ} (hp : AlgMap P) (he : Function.Bijective P) (n : ℕ) :
    1 < |∏ i, P (U x) i|^(n+1) * gauge (U x) := by
  obtain ⟨g⟩ := identify he
  let e := (Fintype.equivFin κ).symm
  let f := e.trans g
  let V : MapV ι (Fin (card κ)) := LinearMap.pi fun i => (coord (e i)).comp U
  have hV : ZMap V := fun _ hv i => hi hv (e i)
  obtain ⟨Q,hq,ht⟩ := rows_twin e f hp he.2
  have ha : ∀ i j, Alg (rowsOf P e f i j) := fun i j => hp (unitV_alg _) _
  have hh := h.inspect hm hV (generic_reindex hg e) ha hq ht n
  have hv : V x = U x ∘ e := rfl
  have hn : product (rowsOf P e f) (V x) = ∏ i, P (U x) i := by
    rw [product,hv,← f.prod_comp (P (U x))]
    exact Finset.prod_congr rfl fun _ _ => rows_eval ..
  have hc : gauge (V x) = gauge (U x) := congrArg (1 + ·) (e.sum_comp fun i => |U x i|)
  rwa [hn,hc] at hh

#print axioms Passes.high
end CubicMin.Explicit
