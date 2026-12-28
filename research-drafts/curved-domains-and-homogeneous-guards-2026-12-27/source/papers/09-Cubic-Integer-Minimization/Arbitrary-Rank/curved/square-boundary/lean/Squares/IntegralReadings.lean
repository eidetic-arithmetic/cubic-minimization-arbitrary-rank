import Squares.LiftBase

/-!
An integral height read on the original domain, two positive diagonal
weights, and enough residual readings to recover every lattice point.
-/
noncomputable section
namespace Squares.One
variable {I : Type}

def AffineInt (f : (I → ℤ) → ℤ) : Prop :=
  ∀ x y, f (x+y) + f 0 = f x + f y

structure Readings (D : Set (I → ℤ)) where
  X : (I → ℤ) → ℤ
  M : (I → ℤ) → ℤ
  T : (I → ℤ) → ℤ
  R : (I → ℤ) → I → ℤ
  ax : AffineInt X
  am : AffineInt M
  atime : AffineInt T
  ar : ∀ i, AffineInt (fun z => R z i)
  a : ℤ
  b : ℤ
  N : ℤ
  pa : 0 < a
  pb : 0 < b
  pn : 0 < N
  recover : ∀ z z', X z = X z' → M z = M z' → T z = T z' → R z = R z' → z = z'
  bound : ∀ z ∈ D, a*(X z)^2+b*(M z)^2 ≤ T z
  L : LiftBase I
  lift : ∀ x m : ℤ, let z := L.atPair x m; z ∈ D ∧ X z = N*x ∧ M z = N*m ∧
                       T z = a*(N*x)^2+b*(N*m)^2 ∧ R z = 0

namespace Guard.Axes
variable {Q : Guard I} {o : I → ℤ}

structure Scaled (E : Axes Q o) where
  X : (I → ℤ) → ℤ
  M : (I → ℤ) → ℤ
  T : (I → ℤ) → ℤ
  R : (I → ℤ) → I → ℤ
  a : ℤ
  b : ℤ
  d : ℤ
  c : ℤ
  pa : 0 < a
  pb : 0 < b
  pd : 0 < d
  pc : 0 < c
  wa : (a : ℚ) = c*E.a
  wb : (b : ℚ) = c*E.b
  σx : ∀ z, (X z : ℚ) = d*E.X (castGrid (z-o))
  σm : ∀ z, (M z : ℚ) = d*E.M (castGrid (z-o))
  σt : ∀ z, (T z : ℚ) = c*d^2*Q.height o (castGrid (z-o))
  σr : ∀ z i, (R z i : ℚ) = d*(E.rest (castGrid (z-o)) i)

theorem scale [Fintype I] (E : Axes Q o) : Nonempty E.Scaled := by
  let L : Option (Option (Option I)) → Price (I → ℚ)
    | none => E.X
    | some none => E.M
    | some (some none) => Q.height o
    | some (some (some i)) => (LinearMap.proj i).comp E.rest
  obtain ⟨d,hd,P,hP⟩ := prices L
  obtain ⟨c,a,b,hc,ha,hb,ea,eb⟩ := E.weights
  refine ⟨fun z => P none (z-o),fun z => P (some none) (z-o),
    fun z => c*d*P (some (some none)) (z-o),
    fun z i => P (some (some (some i))) (z-o),
    a,b,d,c,ha,hb,hd,hc,ea,eb,fun z => hP _ _,fun z => hP _ _,fun z => ?_,
    fun z i => hP _ _⟩
  rw [Int.cast_mul,Int.cast_mul,hP]
  simp only [L]
  ring

theorem affine_of {f : (I → ℤ) → ℤ} {k : ℚ} {l : Price (I → ℚ)}
    (h : ∀ z, (f z : ℚ) = k*l (castGrid (z-o))) : AffineInt f := by
  intro x y
  apply Int.cast_injective (α := ℚ)
  have sub (z : I → ℤ) : castGrid (z-o) = castGrid z - castGrid o := by
    funext i
    simp [castGrid]
  have add : castGrid (x+y) = castGrid x + castGrid y := by funext i; simp [castGrid]
  have zero : castGrid (0 : I → ℤ) = 0 := by funext i; simp [castGrid]
  simp only [Int.cast_add,h,sub,add,zero,map_sub,map_add,map_zero]
  ring

end Guard.Axes
end Squares.One
