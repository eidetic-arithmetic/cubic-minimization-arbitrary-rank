import Squares.OneSquare

/-!
Under a lower bound on the epigraph, properness just on the bottom
forces finite sublevels on each individual free lattice at any height.
The price need not be independent of height.
-/

noncomputable section
namespace Squares.One.Pencil
open Polynomial Set Sheet
variable {I : Type} [Fintype I] [DecidableEq I] {F : Sheet I} {s : ℤ[X]}
  {P : Pencil (I → ℚ)} {d : Price (I → ℚ)}
  (g : P.Grid F d 0) (hb : F.Bounded (epi s)) (hc : F.Coercive (Sheet.graph s))
include g hb hc

theorem Grid.bottom_strict (x : ℤ) (v : I → ℤ) (hv : v ≠ 0) :
    0 < P.H x ((eval x s:ℤ):ℚ) (castGrid v) (castGrid v) := by
  let t := eval x s
  obtain ⟨m,hm⟩ := g.lower hb
  have signs := Form.of_lower (H := P.H x t) (l := P.price d x t)
    (c := P.scalar x t + P.margin x t - m) (by
      intro w
      have l := hm x t (show (x,t) ∈ epi s from le_refl (eval x s)) w
      unfold raw at l
      linarith only [l])
  by_contra! h
  have zero := le_antisymm h (signs.1 (castGrid v))
  change P.H x t (castGrid v) (castGrid v) = 0 at zero
  have linear := signs.2 _ zero
  have line (k : ℤ) : F.val (x,t) (k • v) = F.val (x,t) 0 := by
    have eq : castGrid (k • v) = (k:ℚ) • castGrid v := by
      funext i
      simp [castGrid]
    apply Int.cast_injective (α := ℚ)
    rw [← g,← g]
    have c0 : castGrid (0 : I → ℤ) = 0 := by ext; simp [castGrid]
    simp only [smul_zero,zero_add,eq,c0,raw,map_smul,LinearMap.smul_apply,smul_eq_mul,
      zero,linear,map_zero,mul_zero]
  apply Set.infinite_univ (α := ℤ)
  apply Set.Finite.of_injOn (f := fun k : ℤ => ((x,t),k • v)) _ _ (hc (F.val (x,t) 0))
  · exact fun k _ => ⟨rfl,(line k).le⟩
  intro a _ b _ e
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact mul_right_cancel₀ hi (congrFun (congrArg Prod.snd e) i)

theorem Grid.fibres (x t : ℤ) (ht : eval x s ≤ t) :
    ∀ m, {z | F.val (x,t) z ≤ m}.Finite := by
  have he : ¬ F.Escapes (epi s) := fun e => hb.not_unbounded e.unbounded
  obtain ⟨_,_,_,pos⟩ := (g.columns he 0).center
  obtain ⟨m,hm⟩ := hb
  refine StrictMidpoint.finite ?_ ⟨m,hm _ ht⟩
  intro z v hv
  have h0 := g.bottom_strict ⟨m,hm⟩ hc x v hv
  have h1 : 0 < P.H x t (castGrid v) (castGrid v) := by
    have u := mul_nonneg (sub_nonneg.mpr (Int.cast_le (R := ℚ) |>.mpr ht)) (pos (castGrid v))
    simp only [H,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h0 ⊢
    linarith only [u,h0]
  have ea : castGrid (z+v) = castGrid z + castGrid v := by funext; simp [castGrid]
  have es : castGrid (z-v) = castGrid z - castGrid v := by funext; simp [castGrid]
  apply Int.cast_lt (R := ℚ) |>.mp
  rw [Int.cast_mul,Int.cast_add,← g,← g,← g,ea,es]
  simp only [smul_zero,zero_add,raw,map_add,map_sub,LinearMap.add_apply,
    LinearMap.sub_apply,Int.cast_ofNat]
  linarith only [h1]

end Squares.One.Pencil
