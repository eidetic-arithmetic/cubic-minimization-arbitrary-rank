import CubicPowerShift
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Recover a translate using one homogeneous relation lattice.
The first coordinate is the exponent of the prescribed ratio. A
Bézout combination gives a point of the desired fiber when it exists.
If it does not, the construction still gives a valid lattice point. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Module
variable {ι : Type} [Fintype ι] {M : Op ι}

namespace Relation
variable (P : Submodule ℤ (Option ι → ℤ)) {k : ℕ} (b : Basis (Fin k) ℤ P)

def first : P →ₗ[ℤ] ℤ := (LinearMap.proj none).comp P.subtype

def point : P :=
  let f := fun i => first P (b i)
  let g := (Finset.univ.gcd_eq_sum_mul f).choose
  (1 / Finset.univ.gcd f) • ∑ i, g i • b i

omit [Fintype ι] in
theorem one (x : P) (hx : x.val none = 1) : (point P b).val none = 1 := by
  let f := fun i => first P (b i)
  let g := (Finset.univ.gcd_eq_sum_mul f).choose
  have hg : Finset.univ.gcd f = ∑ i, f i * g i := (Finset.univ.gcd_eq_sum_mul f).choose_spec
  have hd : Finset.univ.gcd f ∣ 1 := by
    rw [← show first P x = 1 from hx,← b.sum_repr x,map_sum]
    refine Finset.dvd_sum fun i hi => ?_
    rw [map_smul,smul_eq_mul]
    exact dvd_mul_of_dvd_right (Finset.gcd_dvd hi) _
  change first P ((1 / Finset.univ.gcd f) • ∑ i, g i • b i) = 1
  rw [map_smul,smul_eq_mul,map_sum]
  refine (congrArg (fun t => 1 / Finset.univ.gcd f * t) ?_).trans (Int.ediv_mul_cancel hd)
  rw [hg]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

end Relation

namespace SignDomain
variable (d : SignDomain M) (l : Form ι) (a : ℝ*)

def relations : Submodule ℤ (Option ι → ℤ) where
  carrier := {x | zvec (x ∘ some) ∈ d.V ∧ l (M (zvec (x ∘ some))) = a * (x none : ℝ*)}
  zero_mem' := by
    change zvec 0 ∈ d.V ∧ l (M (zvec 0)) = a * ((0 : ℤ) : ℝ*)
    simp
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    change zvec (x ∘ some + y ∘ some) ∈ d.V ∧
      l (M (zvec (x ∘ some + y ∘ some))) = a * ((x none + y none : ℤ) : ℝ*)
    rw [zvec_add,map_add,map_add,h,k,Int.cast_add,mul_add]
    exact ⟨d.V.add_mem hx hy,rfl⟩
  smul_mem' := by
    rintro r x ⟨hx,h⟩
    have he : zvec ((r • x) ∘ some) = (r : ℝ*) • zvec (x ∘ some) := by
      funext i; simp [zvec]
    change zvec ((r • x) ∘ some) ∈ d.V ∧
      l (M (zvec ((r • x) ∘ some))) = a * ((r * x none : ℤ) : ℝ*)
    rw [he,map_smul,map_smul,h,Int.cast_mul,smul_eq_mul,mul_left_comm]
    exact ⟨d.V.smul_mem _ hx,rfl⟩

def representative : Space ι :=
  let P := d.relations l a
  let b := P.basisOfPid (Pi.basisFun ℤ (Option ι))
  zvec ((Relation.point P b.2).val ∘ some)

theorem representative_spec :
    d.representative l a ∈ d.V ∧ ZedV (d.representative l a) ∧
    ∀ x ∈ d.V, ZedV x → l (M x) = a → l (M (d.representative l a)) = a := by
  let P := d.relations l a
  let b := P.basisOfPid (Pi.basisFun ℤ (Option ι))
  let p := Relation.point P b.2
  refine ⟨p.property.1,zvec_zed _,?_⟩
  intro x hx hz he
  obtain ⟨u,rfl⟩ := hz.exact
  let w : P := ⟨fun j => j.elim 1 u,hx,by
    change l (M (zvec u)) = a * ((1:ℤ) : ℝ*)
    rwa [Int.cast_one,mul_one]⟩
  have ho : p.val none = 1 := Relation.one P b.2 w rfl
  exact p.property.2.trans (by rw [ho,Int.cast_one,mul_one])

#print axioms representative_spec
end SignDomain
end CubicMin
