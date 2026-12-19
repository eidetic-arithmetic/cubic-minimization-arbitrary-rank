import CubicKernel
import Mathlib.LinearAlgebra.Projection

/-! A linear extension of standard part. Values at infinite arguments
are immaterial. This will discard the unbounded off-diagonal entries
in an infinitesimal symmetry without changing any prescribed finite entry. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Hyperreal ArchimedeanClass

structure Retraction where
  val : ℝ* →+ ℝ*
  real : ∀ x, Std (val x)
  hom : ∀ ⦃a⦄, Std a → ∀ x, val (a*x) = a * val x
  finite : ∀ ⦃x⦄, Lim x → val x = sh x

theorem has_retraction : Nonempty Retraction := by
  let _ : Module ℝ ℝ* := coeRingHom.toRingHom.toModule
  let V : Submodule ℝ ℝ* := {
    carrier := {x | Lim x}
    zero_mem' := Lim.zero
    add_mem' := fun hx hy => Lim.add hx hy
    smul_mem' := fun r _ hx => (Lim.real r).mul hx }
  let f : V →ₗ[ℝ] ℝ := {
    toFun := fun x => stdPart x.val
    map_add' := fun x y => stdPart_add x.property y.property
    map_smul' := fun r x => by
      change stdPart ((r : ℝ*) * x.val) = r * stdPart x.val
      rw [stdPart_mul (Lim.real r) x.property, stdPart_coe] }
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f
  refine ⟨coeRingHom.toRingHom.toAddMonoidHom.comp g.toAddMonoidHom,
    fun x => Std.real _,?_,?_⟩
  · intro a ha x
    change (↑(g (a*x)) : ℝ*) = a * ↑(g x)
    have hc : (↑(stdPart a) : ℝ*) = a := ha
    rw [← hc]
    change (↑(g ((stdPart a) • x)) : ℝ*) = _
    rw [map_smul, smul_eq_mul, coe_mul]
  · intro x hx
    change (↑(g x) : ℝ*) = ↑(stdPart x)
    apply coe_eq_coe.mpr
    exact DFunLike.congr_fun hg (⟨x,hx⟩ : V)

namespace Retraction
variable {ι κ : Type} (π : Retraction) {x y : ℝ*} {u v : Space ι}

def vec (u : Space ι) : Space ι := fun i => π.val (u i)

theorem std (u : Space ι) : StdV (π.vec u) := fun _ => π.real _
theorem near (h : Near x y) : π.val x = y := (π.finite h.lim).trans h.part
theorem nearV (h : NearV u v) : π.vec u = v := funext fun i => π.near (h i)
theorem fixed (h : StdV u) : π.vec u = u := π.nearV h.near
theorem add (u v : Space ι) : π.vec (u+v) = π.vec u + π.vec v :=
  funext fun _ => map_add π.val _ _
theorem smul (hx : Std x) (u : Space ι) : π.vec (x • u) = x • π.vec u :=
  funext fun _ => π.hom hx _

variable [Fintype ι]

theorem form {l : Form ι} (hl : StdL l) (u : Space ι) :
    π.val (l u) = l (π.vec u) := by
  rw [Form.expand l u, map_sum, Form.expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (u i),π.hom (hl (unitV_std i)),mul_comm]
  rfl

theorem map {P : MapV ι κ} (hp : StdMap P) (u : Space ι) :
    π.vec (P u) = P (π.vec u) := funext fun j => π.form (hp.row j) u

theorem kernel {P : MapV ι κ} (hp : StdMap P) (h : P u = 0) : P (π.vec u) = 0 := by
  rw [← π.map hp,h,π.fixed StdV.zero]

end Retraction
#print axioms has_retraction
end CubicMin
