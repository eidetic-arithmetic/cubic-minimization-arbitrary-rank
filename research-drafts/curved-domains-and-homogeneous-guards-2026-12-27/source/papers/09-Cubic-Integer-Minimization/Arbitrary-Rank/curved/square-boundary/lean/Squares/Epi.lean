import Squares.Period

/-!
An exact structural theorem for a cubic pencil on an integer polynomial
epigraph. The initial hypotheses are the objective identity on the original
grid and the ability to form polynomial slices. No positivity of the pencil
or assumption about the adjusted scalar coefficients is required.
-/
noncomputable section
namespace Squares.One.Pencil
open Polynomial Filter Set

variable {I : Type} [Fintype I] {P : Pencil (I → ℚ)} {d : Price (I → ℚ)}
  {F : Sheet I} {e : I → ℚ} {s : ℤ[X]}

theorem Grid.zero [DecidableEq I] (g : P.Grid F 0 e) (safe : P.Safe s)
    (hs : Tall s) (he : ¬ F.Escapes (Sheet.epi s)) (ha : P.a = 0) :
    ∃ D, F.Localizes s D := by
  obtain ⟨z,p,h⟩ := safe.shift ha
  obtain ⟨D,hD,j,hj⟩ := clear_period e z
  let S : Stair ℤ (I → ℤ) := ⟨fun x => eval x s,D,hD,j⟩
  refine ⟨D,fun m => ?_⟩
  filter_upwards [g.nondecreasing h hD hj safe hs he] with x hx
  rintro ⟨t,ht,v,hv⟩
  obtain ⟨⟨a,u,w⟩,hu,k,hk,e⟩ := S.split ⟨x,t,v⟩ ht
  change Site.mk a (u+D*k) (w+k • j) = Site.mk x t v at e
  injection e with ex et ev
  subst a t v
  exact ⟨u,(Sheet.mem_band s).mpr hu,w,(hx u hu.1 w k hk).trans hv⟩

theorem Grid.localizes (g : P.Grid F d 0) (hs : Tall s)
    (he : ¬ F.Escapes (Sheet.epi s)) : ∃ D, F.Localizes s D := by
  classical
  obtain ⟨N,p,gn,h⟩ := g.normalize he
  rcases h.cube.eq_or_lt with ha | ha
  · exact gn.zero h hs he ha.symm
  exact ⟨1,gn.positive h hs ha⟩

theorem Grid.regular (g : P.Grid F d 0) (hs : Tall s) : F.Regular (Sheet.epi s) :=
  Sheet.regular_epi (g.localizes hs)

theorem Grid.trichotomy (g : P.Grid F d 0) (hs : Tall s) :
    (F.Unbounded (Sheet.epi s) ∧ F.Escapes (Sheet.epi s)) ∨
      (F.Attained (Sheet.epi s) ∧ F.Flat (Sheet.epi s) ∧ ¬ F.Coercive (Sheet.epi s)) ∨
      (F.Attained (Sheet.epi s) ∧ F.Coercive (Sheet.epi s)) :=
  (g.regular hs).trichotomy (Sheet.epi_nonempty s)

end Squares.One.Pencil
