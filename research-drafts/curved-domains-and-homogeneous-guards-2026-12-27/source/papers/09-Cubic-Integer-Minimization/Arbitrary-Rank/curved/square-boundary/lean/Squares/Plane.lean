import Squares.Axes

/-! Integral coordinates determined by two successive prices. -/
noncomputable section
namespace Squares.One.Lattice
open Squares.One.Cubic

structure Plane {I : Type} (X Y : Charge I) (n : ℕ) where
  p : I → ℤ
  u : I → ℤ
  B : (Fin n → ℤ) →ₗ[ℤ] (I → ℤ)
  xp : X p < 0
  xu : X u = 0
  yu : Y u < 0
  xs : ∀ z, ∃ k : ℤ, X z = (k : ℚ)*X p
  ys : ∀ z, X z = 0 → ∃ k : ℤ, Y z = (k : ℚ)*Y u
  inj : Function.Injective B
  range : ∀ z, (X z = 0 ∧ Y z = 0) ↔ ∃ v, B v = z

namespace Plane
variable {I : Type} {X Y : Charge I} {n : ℕ}

theorem exists_of [Fintype I] (hx : ∃ z, X z ≠ 0) (hy : ∃ z, X z = 0 ∧ Y z ≠ 0) :
    ∃ n, Nonempty (Plane X Y n) := by
  obtain ⟨p,_,hp,hk⟩ := generator X ⊤ (by simpa using hx)
  obtain ⟨u,hxu,hu,hl⟩ := generator Y X.ker hy
  obtain ⟨n,B,inj,range⟩ := basis (X.ker ⊓ Y.ker)
  exact ⟨n,⟨p,u,B,hp,hxu,hu,fun z => hk z (by simp),hl,inj,range⟩⟩

variable (P : Plane X Y n)

def useFrame := frame 0 P.p P.u P.B

theorem prices (w : Var (Fin n) → ℤ) :
    X (P.useFrame w) = (w .x : ℚ)*X P.p ∧
    Y (P.useFrame w) = (w .x : ℚ)*Y P.p + (w .t : ℚ)*Y P.u := by
  obtain ⟨hx,hy⟩ := (P.range _).mpr ⟨fun i => w (.free i),rfl⟩
  simp only [useFrame,frame,map_add,zero_add,map_smul,P.xu,hx,hy,smul_zero,add_zero]
  simp

theorem bijective : Function.Bijective P.useFrame := by
  constructor
  · intro v w e
    have ex := congrArg X e
    have ey := congrArg Y e
    rw [(P.prices v).1,(P.prices w).1] at ex
    have x : v .x = w .x := by exact_mod_cast mul_right_cancel₀ P.xp.ne ex
    rw [(P.prices v).2,(P.prices w).2,x,add_right_inj] at ey
    have t : v .t = w .t := by exact_mod_cast mul_right_cancel₀ P.yu.ne ey
    simp only [useFrame,frame,x,t,add_right_inj] at e
    funext i
    cases i with
    | x => exact x
    | t => exact t
    | free i => exact congrFun (P.inj e) i
  intro z
  obtain ⟨x,hx⟩ := P.xs z
  have h : X (z-x • P.p) = 0 := by rw [map_sub,map_smul,hx,zsmul_eq_mul,sub_self]
  obtain ⟨t,ht⟩ := P.ys _ h
  have k : X (z-x • P.p-t • P.u) = 0 ∧ Y (z-x • P.p-t • P.u) = 0 := by
    constructor
    · rw [map_sub,h,map_smul,P.xu,smul_zero,sub_self]
    rw [map_sub,map_smul,ht,zsmul_eq_mul,sub_self]
  obtain ⟨v,hv⟩ := (P.range _).mp k
  refine ⟨join x t v,?_⟩
  simp only [useFrame,frame,join,zero_add,hv]
  abel

end Plane
end Squares.One.Lattice
