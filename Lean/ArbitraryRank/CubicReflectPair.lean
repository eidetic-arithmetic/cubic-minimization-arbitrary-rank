import CubicReflections
import CubicIndecomposable

/-! Semilinear transport and the nonvanishing test for the finite
configuration. We use the restriction of the original tensor. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois.Fiber
open scoped Classical
open Equiv CubicSupports
variable {ι : Type} {F : Tensor ι} {P A S : M ι} {f : Marked ι} {u : Space ι}

def W (i : Fiber P A S) : Submodule K (piece S) where
  carrier := {x | proj i x.val = x.val}
  zero_mem' := map_zero _
  add_mem' := fun {x y} hx hy => (map_add (proj i) x.val y.val).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := fun a x hx => (map_smul (proj i) a x.val).trans (congrArg (a • ·) hx)

theorem mem_W (i : Fiber P A S) (x : piece S) : x ∈ W i ↔ proj i x.val = x.val := Iff.rfl

def project (h : F.Grade P A) (i : Fiber P A S) : piece S →ₗ[K] piece S :=
  ((proj i).comp (piece S).subtype).codRestrict (piece S) (fun x => (grade i h).pa x.val)

theorem project_val (h : F.Grade P A) (i : Fiber P A S) (x : piece S) :
    (project h i x).val = proj i x.val := rfl

theorem retract (h : F.Grade P A) (hf : F.Faithful) (hi : F.Invariant A)
    (i : Fiber P A S) : Retracts (fun j : Fiber P A S => W j) (W i) (project h i) := by
  refine ⟨fun x => (grade i h).aa _,fun _ hx => Subtype.ext hx,?_⟩
  intro j x hx
  have he := (grade j h).preserves hf (grade i h) (invariant j hi) x.val
  rw [(mem_W ..).mp hx] at he
  exact he

variable [Fintype ι]

theorem reflected_pair (h : F.RealGrade P A) (he : Extension f F) (hu : f.Axis u)
    {g : G} (hg : twist g P = S) (x : piece S)
    (hx : twist g A x.val ≠ x.val) : ∃ z, F.B x.val (act (reflection g) x.val) z ≠ 0 := by
  let v := act g⁻¹ x.val
  have hv : P v = v := by
    apply act_inj g
    rw [← twist_act,hg,show act g v = x.val from act_inv' g _,on_piece]
  by_contra! h0
  have hz : F.HermitianNull v := by
    refine ⟨by rw [← hv,h.part.time],fun z => ?_⟩
    apply g.injective
    rw [← F.stable,map_zero]
    have he' : act g (act cc v) = act (reflection g) x.val := rfl
    rw [he',show act g v = x.val from act_inv' g _,h0]
  have ha := (h.detects he hu h.real hz).trans hv
  apply hx
  simpa only [← twist_act,v,act_inv'] using congrArg (act g) ha

theorem transport (h : F.RealGrade P A) (he : Extension f F) (hu : f.Axis u)
    {i : Fiber P A S} {a : Perm (Fiber P A S)} (ha : Reflects i a)
    {x : piece S} (hx : x ≠ 0) :
    ∃ y : piece S, y ≠ 0 ∧ (∀ j, y ∈ W (a j) ↔ x ∈ W j) ∧
      (x ∉ W i → ∃ z, F.cut S x y z ≠ 0) := by
  obtain ⟨g,hg,hi,hact⟩ := ha
  have hy : S (act (reflection g) x.val) = act (reflection g) x.val := by
    calc
      _ = twist (reflection g) S (act (reflection g) x.val) := by rw [hact.1]
      _ = _ := by rw [twist_act,on_piece]
  let y : piece S := ⟨_,hy⟩
  refine ⟨y,?_,?_,?_⟩
  · intro hh
    apply hx
    apply Subtype.ext
    exact act_inj (reflection g) ((congrArg Subtype.val hh).trans (act_zero _).symm)
  · intro j
    rw [mem_W,mem_W,hact.2]
    change twist _ _ (act _ x.val) = act _ x.val ↔ _
    rw [twist_act,(act_inj _).eq_iff]
  intro hn
  obtain ⟨z,hz⟩ := reflected_pair h he hu hg x (by rw [hi];exact hn)
  have hs := (atom i h.atom).toFactor
  refine ⟨hs.extract z,?_⟩
  change F.B x.val y.val (S z) ≠ 0
  rw [← hs.last,on_piece]
  exact hz

#print axioms transport
end CubicMin.Galois.Fiber
