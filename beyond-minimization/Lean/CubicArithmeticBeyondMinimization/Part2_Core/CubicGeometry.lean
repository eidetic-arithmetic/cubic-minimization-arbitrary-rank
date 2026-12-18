import CubicArithmeticBeyondMinimization.Part2_Core.CubicSupports
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Extending maximal supports by means of projections and triple products

The form is an actual trilinear form on a vector space over a field.
The assumptions on reflected vectors use only the support transport
and nonvanishing conditions supplied by conjugation in the application.
-/

set_option autoImplicit false

namespace CubicSupports
open Equiv Module

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def supp (W : ι → Submodule K V) (v : V) : Set ι := {i | v ∈ W i}

def supports (W : ι → Submodule K V) : Set (Set ι) :=
  {A | ∃ v : V, v ≠ 0 ∧ supp W v = A}

/-- A retraction onto U preserving each of the spaces W i. -/
structure Retracts (W : ι → Submodule K V) (U : Submodule K V)
    (P : V →ₗ[K] V) : Prop where
  into : ∀ x, P x ∈ U
  fixes : ∀ ⦃x⦄, x ∈ U → P x = x
  preserves : ∀ i, ∀ ⦃x⦄, x ∈ W i → P x ∈ W i

abbrev Tri (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] V →ₗ[K] K

/-- The conditions on the spaces, form and projections after the
algebraic and Galois descent steps in the paper. -/
structure Configuration (R : Family ι) (W : ι → Submodule K V)
    (P : ι → V →ₗ[K] V) (B : Tri K V) : Prop where
  nonempty : ∃ i v, v ≠ 0 ∧ v ∈ W i
  common : ∀ v, (∀ i, v ∈ W i) → v = 0
  retract : ∀ i, Retracts W (W i) (P i)
  cyclic : ∀ x y z, B x y z = B y z x
  isotropic : ∀ i, ∀ ⦃x y⦄, x ∈ W i → y ∈ W i → ∀ z, B x y z = 0
  polar : ∀ i x y z, B (P i x) y z + B x (P i y) z + B x y (P i z) = B x y z
  transport : ∀ ⦃i a⦄, R.atCenter i a → ∀ ⦃x : V⦄, x ≠ 0 →
    ∃ y : V, y ≠ 0 ∧ (∀ j, y ∈ W (a j) ↔ x ∈ W j) ∧
      (x ∉ W i → ∃ z, B x y z ≠ 0)

variable {R : Family ι} {W : ι → Submodule K V} {P : ι → V →ₗ[K] V}
  {B : Tri K V} {x y z : V} {i : ι} {a : Perm ι}

theorem image_supp (ha : R.atCenter i a) (h : ∀ j, y ∈ W (a j) ↔ x ∈ W j) :
    a '' supp W x = supp W y := by
  ext j
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact (h k).mpr hk
  · intro hj
    exact ⟨a j, (h _).mp (by rw [R.invol ha]; exact hj), R.invol ha j⟩

namespace Configuration
variable (c : Configuration R W P B)
include c

theorem closed (hx : x ≠ 0) : Closed R (supp W x) := by
  intro i a ha j hj hk
  obtain ⟨y,_,hy,pair⟩ := c.transport ha hx
  by_contra hi
  obtain ⟨z,hz⟩ := pair hi
  exact hz (c.isotropic (a j) hk ((hy j).mpr hj) z)

theorem image {A : Set ι} (ha : R.atCenter i a) (h : A ∈ supports W) :
    a '' A ∈ supports W := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨w,hw,h,_⟩ := c.transport ha hv
  exact ⟨w,hw,(image_supp ha h).symm⟩

theorem image_maximal (ha : R.atCenter i a) (hx : Maximal (· ∈ supports W) (supp W x))
    (hxy : a '' supp W x = supp W y) :
    Maximal (· ∈ supports W) (supp W y) := by
  refine ⟨hxy ▸ c.image ha hx.1, ?_⟩
  intro A hA h
  rw [← hxy] at h ⊢
  have inc : supp W x ⊆ a '' A := by
    intro j hj
    exact ⟨a j, h (Set.mem_image_of_mem a hj), R.invol ha j⟩
  have sub := hx.2 (c.image ha hA) inc
  intro j hj
  exact ⟨a j, sub (Set.mem_image_of_mem a hj), R.invol ha j⟩

theorem kill (hx : Maximal (· ∈ supports W) (supp W x)) (hi : i ∉ supp W x) :
    P i x = 0 := by
  by_contra h
  have e := hx.2 (show supp W (P i x) ∈ supports W from ⟨_,h,rfl⟩)
    (fun j hj => (c.retract i).preserves j hj)
  exact hi (e ((c.retract i).into x))

theorem separate (h : B x y z ≠ 0) : Disjoint (supp W x) (supp W y) :=
  Set.disjoint_left.mpr fun j hj hj' => h (c.isotropic j hj hj' z)

variable [Finite ι]

/-- A third vector with largest possible support retains every index
outside the first two supports. -/
theorem third (hx : Maximal (· ∈ supports W) (supp W x))
    (hy : Maximal (· ∈ supports W) (supp W y)) (h : B x y z ≠ 0) :
    ∃ w, B x y w ≠ 0 ∧ ∀ j, j ∈ supp W x ∨ j ∈ supp W y ∨ j ∈ supp W w := by
  let S : Set (Set ι) := {A | ∃ t : V, B x y t ≠ 0 ∧ supp W t = A}
  obtain ⟨_,⟨w,hw,rfl⟩,maxW⟩ := (Set.toFinite S).exists_maximal
    (show S.Nonempty from ⟨_,z,h,rfl⟩)
  refine ⟨w,hw,fun j => ?_⟩
  by_cases hj : j ∈ supp W x
  · exact .inl hj
  right
  by_cases hk : j ∈ supp W y
  · exact .inl hk
  right
  have e := c.polar j x y w
  simp only [c.kill hx hj, c.kill hy hk, map_zero, LinearMap.zero_apply, zero_add] at e
  have f : B x y (P j w) ≠ 0 := e.symm ▸ hw
  have g := maxW (show supp W (P j w) ∈ S from ⟨_,f,rfl⟩)
    (fun k hk => (c.retract j).preserves k hk)
  exact g ((c.retract j).into w)

/-- Extension of any maximal support using any reflection centered outside it. -/
theorem partition (hx : x ≠ 0) (hm : Maximal (· ∈ supports W) (supp W x))
    (hi : i ∉ supp W x) (ha : R.atCenter i a) :
    ∃ w : V, w ≠ 0 ∧ Parts R (supp W x) (a '' supp W x) (supp W w) := by
  obtain ⟨y,hy,t,u⟩ := c.transport ha hx
  have e := image_supp ha t
  obtain ⟨z,hz⟩ := u hi
  obtain ⟨w,hw,cover⟩ := c.third hm (c.image_maximal ha hm e) hz
  have nz : w ≠ 0 := by
    intro h
    exact hw (by rw [h, map_zero])
  have ne : (supp W x).Nonempty := by
    by_contra h
    obtain ⟨j,v,vne,hv⟩ := c.nonempty
    have inc : supp W x ⊆ supp W v := fun k hk => False.elim (h ⟨k,hk⟩)
    exact h ⟨j,hm.2 (show supp W v ∈ supports W from ⟨_,vne,rfl⟩) inc hv⟩
  have ni : i ∉ supp W y := fun h =>
    hi ((t i).mp (by rw [(R.fixed ha i).mpr rfl]; exact h))
  rw [e]
  refine ⟨w,nz,c.closed hx,c.closed hy,c.closed nz,ne,e ▸ ne.image a,
    ⟨i,((cover i).resolve_left hi).resolve_left ni⟩,c.separate hw,?_,?_,cover⟩
  · exact c.separate (show B y w x ≠ 0 from by rw [← c.cyclic]; exact hw)
  · exact c.separate (show B w x y ≠ 0 from by rw [c.cyclic]; exact hw)

theorem extend {A : Set ι} (hA : Maximal (· ∈ supports W) A) :
    ∃ D E, Parts R A D E := by
  obtain ⟨⟨v,hv,rfl⟩,m⟩ := hA
  have t : ∃ i, i ∉ supp W v := by
    by_contra! e
    exact hv (c.common v e)
  obtain ⟨i,hi⟩ := t
  obtain ⟨a,ha⟩ := R.available i
  obtain ⟨w,_,h⟩ := c.partition hv ⟨⟨_,hv,rfl⟩,m⟩ hi ha
  exact ⟨_,_,h⟩

theorem bound (hx : x ≠ 0) : 3 * (supp W x).ncard ≤ Nat.card ι :=
  support_bound (R := R) (S := supports W) ⟨x,hx,rfl⟩ fun _ h m =>
    c.extend ⟨h, fun {_} => m _⟩


end Configuration

end CubicSupports

