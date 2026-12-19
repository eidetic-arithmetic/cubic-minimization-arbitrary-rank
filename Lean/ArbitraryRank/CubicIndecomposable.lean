import CubicAtoms
import CubicEquality

/-! The tensor on a primitive summand meets the indecomposability
and radical hypotheses of the finite reflection theorem. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open CubicSupports
variable {ι : Type} {F : Tensor ι} {S : M ι}

def piece (S : M ι) : Submodule K (V ι) where
  carrier := {v | S v = v}
  zero_mem' := map_zero _
  add_mem' := fun {x y} hx hy => (map_add S x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := fun a _ hx => (map_smul S a _).trans (congrArg (a • ·) hx)

theorem on_piece (v : piece S) : S v.val = v.val := v.property

def Tensor.cut (F : Tensor ι) (S : M ι) : Tri K (piece S) :=
  LinearMap.mk₂ K (fun (x y : piece S) => (F.B x.val y.val).comp (piece S).subtype)
    (by intro a b c;apply LinearMap.ext;intro x;simp)
    (by intro t a b;apply LinearMap.ext;intro x;simp)
    (by intro a b c;apply LinearMap.ext;intro x;simp)
    (by intro t a b;apply LinearMap.ext;intro x;simp)

namespace Tensor

theorem cut_apply (F : Tensor ι) (x y z : piece S) :
    F.cut S x y z = F.B x.val y.val z.val := rfl

def Factor.extract (h : F.Factor S) : V ι →ₗ[K] piece S :=
  S.codRestrict (piece S) h.idem

theorem Factor.value (h : F.Factor S) (x) : (h.extract x).val = S x := rfl
theorem Factor.fixed (h : F.Factor S) (v : piece S) : h.extract v.val = v :=
  Subtype.ext (on_piece v)
theorem Factor.cut (h : F.Factor S) (v : piece S) (x y) :
    F.B v.val x y = F.cut S v (h.extract x) (h.extract y) :=
  h.restrict (on_piece v) x y

theorem Factor.rad (h : F.Factor S) (hf : F.Faithful) (v : piece S)
    (hv : ∀ w z, F.cut S v w z = 0) : v = 0 := by
  apply Subtype.ext
  apply hf
  · rw [← on_piece v,h.time]
  · intro x y;rw [h.cut v,hv]

theorem Atom.indecomposable (hs : F.Atom S) : Indecomposable (F.cut S) := by
  intro X Y h he
  let p := X.projection Y h
  have hp (x : piece S) : p x ∈ X := Submodule.projection_apply_mem h x
  have hq (x : piece S) : x-p x ∈ Y := Submodule.sub_projection_mem h x
  have hc (x y z : piece S) : F.cut S (p x) y z = F.cut S x (p y) z := by
    have h1 := he (p x) (hp x) _ (hq y) z
    have h2 := he (p y) (hp y) _ (hq x) z
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at h1 h2
    rw [h1,cut_apply,F.swap,← cut_apply,← h2,cut_apply,F.swap];rfl
  let t := hs.toFactor.extract
  let R : M ι := (piece S).subtype.comp (p.comp t)
  have hr (x) : R x = (p (t x)).val := rfl
  have hsub : Under R S := fun x => on_piece (p (t x))
  have hf : F.Factor R := by
    refine ⟨⟨fun x => by rw [← hsub x,hs.time],?_⟩,?_⟩
    · intro x y z
      calc
        F.B (R x) y z = F.cut S (p (t x)) (t y) (t z) := hs.cut (p (t x)) y z
        _ = F.cut S (t x) (p (t y)) (t z) := hc ..
        _ = F.cut S (p (t y)) (t x) (t z) := F.swap ..
        _ = F.B (R y) x z := (hs.cut (p (t y)) x z).symm
        _ = F.B x (R y) z := F.swap ..
    intro x
    rw [hr (R x),hr x]
    have hh (v : piece S) : t v.val = v := hs.fixed v
    rw [hh,show p (p (t x)) = p (t x) from Submodule.projection_apply_of_mem_left h (hp _)]
  have hw (x : piece S) : R x.val = (p x).val := by rw [hr,show t x.val = x from hs.fixed x]
  by_cases hn : R = 0
  · left
    apply (Submodule.eq_bot_iff X).mpr
    intro x hx;apply Subtype.ext
    have hh := hw x
    rw [hn,LinearMap.zero_apply,show p x = x from Submodule.projection_apply_of_mem_left h hx] at hh
    exact hh.symm
  right
  apply (Submodule.eq_bot_iff Y).mpr
  intro y hy;apply Subtype.ext
  have hh := hw y
  rw [hs.minimal hf hsub hn,on_piece y,show p y = 0 from
    Submodule.projection_apply_of_mem_right h hy] at hh
  exact hh

end Tensor
#print axioms Tensor.Atom.indecomposable
end CubicMin.Galois
