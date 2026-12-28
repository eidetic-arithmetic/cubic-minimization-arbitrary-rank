import Squares.Centre
import Mathlib.Data.Int.Interval

/-!
One step of the enumeration. The list contains rational polynomials,
represented by integer numerators over a common positive denominator.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

variable {I : Type} [Fintype I] [DecidableEq I] {G : Matrix I I ℤ[X]}

set_option maxHeartbeats 550000 in
theorem Active.coordinate (h : Active G) (hs : ∀ i j, G i j = G j i)
    (hp : PositiveTail G) (b : I → ℤ[X]) {d : ℤ} (hd : 0 < d)
    (i : I) (hi : ∀ k, (G k k).natDegree ≤ (G i i).natDegree) :
    ∃ D : ℤ, 0 < D ∧ ∃ s : Set ℤ[X], s.Finite ∧
      ∀ᶠ x in atTop, ∀ z, Optimal G b d x z → ∃ a ∈ s, D * z i = eval x a := by
  have nq : G.det * C d ≠ 0 := mul_ne_zero h.nonsingular (by simp [hd.ne'])
  obtain ⟨F⟩ := floor_plan (centreNum G b i) nq
  let B := radiusCap G i
  let f : ℤ × ℤ → ℤ[X] := fun (r,k) => F.num r + C (F.d*k)
  let S := Icc 0 F.d ×ˢ Icc (-B) B
  refine ⟨F.d,F.pos,f '' S,((finite_Icc (0 : ℤ) F.d).prod (finite_Icc (-B) B)).image f,?_⟩
  filter_upwards [F.affine, h.window hs hp i hi, eventually_ne h.nonsingular] with x hx hw hn
  intro z hz
  let k := z i - ⌊centre G b d x i⌋
  have km : k ∈ Icc (-B) B := abs_le.mp (hw _ z (hz.nearest hn hs))
  have rm : x % F.d ∈ Icc 0 F.d :=
    ⟨Int.emod_nonneg x F.pos.ne',(Int.emod_lt_of_pos _ F.pos).le⟩
  refine ⟨f (x % F.d,k), ⟨(x % F.d,k),⟨rm,km⟩,rfl⟩,?_⟩
  have eq : ⌊fracEval (centreNum G b i) (G.det * C d) x⌋+k = z i :=
    by simp [k,centre]
  exact (congrArg (F.d * ·) eq).symm.trans (hx k)

end Squares.One
