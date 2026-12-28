import Squares.WeightedExpansion
import Squares.Fits
import Squares.Degree

/-! A fixed cubic in independent coordinates with a single parameter square.
The variables addressed by the square are free, disjoint from the guard. -/
noncomputable section
namespace Squares.One
open Joint MvPolynomial

variable {I : Type} {d e : ℕ}

def varying (P : MvPolynomial (Joint I d) ℤ) (i : Fin d) (n : ℤ) :=
  P + (C 6 * X (liftIndex (.digit i)) - C n * (C 6 * X (liftIndex .one)))^2

theorem varying_degree (P : MvPolynomial (Joint I d) ℤ) (h : P.totalDegree ≤ 3)
    (i : Fin d) (n : ℤ) : (varying P i n).totalDegree ≤ 3 := by
  apply (totalDegree_add _ _).trans
  refine max_le h ?_
  have le (p : MvPolynomial (Joint I d) ℤ) (c : ℤ) (hp : p.totalDegree ≤ 1) :
      (C c*p).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hp)
  have he := (totalDegree_sub _ _).trans (max_le
    (le (X (liftIndex (.digit i))) 6 (totalDegree_X _).le)
    (le _ n (le (X (liftIndex .one)) 6 (totalDegree_X _).le)))
  rw [pow_two]
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add he he).trans (by decide))

namespace Readings
variable [Fintype I] {D : Set (I → ℤ)} (S : Readings D)

theorem adjust_fits : Fits (fun z : Joint I d → ℤ => S.adjust z) 2 := by
  have x : Fits (fun z : Joint I d → ℤ => S.X (base z)) 1 :=
    Fits.affine (fun u v => S.ax (base u) (base v))
  have y : Fits (fun z : Joint I d → ℤ => Joint.price z) 1 :=
    Fits.var (I := Joint I d) (.inr ⟨.x,by simp⟩)
  have t (i : Slot d) :
      Fits (fun z : Joint I d → ℤ => correction S.a S.b (S.scaledPoint z) i) 2 := by
    have h (j : Extra d) := (Fits.var (I := Joint I d) (Sum.inr j)).sq
    exact Fits.add (Fits.scale (S.a-1) ((h ⟨.u i,by simp⟩).add (h ⟨.q i,by simp⟩)))
      (Fits.scale (S.b-1) ((h ⟨.p i,by simp⟩).add (h ⟨.w i,by simp⟩)))
  have r (i : I) : Fits (fun z : Joint I d → ℤ => (S.R (base z) i)^2) 2 := by
    have h : Fits (fun z : Joint I d → ℤ => S.R (base z) i) 1 :=
      Fits.affine (fun u v => S.ar i (base u) (base v))
    exact h.sq
  have a := (Fits.sum _ t).add (Fits.sum _ r)
  have b := (x.sub (y.scale S.N)).sq
  exact (((a.add b).scale 36).add ((x.scale S.a).up (by decide : 1 ≤ 2))).sub (y.up (by decide))

omit [Fintype I] in
theorem scaled_affine (z y : Joint I d → ℤ) :
    pack (S.scaledPoint (z+y)) + pack (S.scaledPoint (0 : Joint I d → ℤ)) =
    pack (S.scaledPoint z) + pack (S.scaledPoint y) := by
  funext i
  cases i with
  | x =>
    have eq := congrArg (S.a * ·) (S.ax (base z) (base y))
    rw [mul_add,mul_add] at eq
    exact eq
  | m =>
    have eq := congrArg (S.b * ·) (S.am (base z) (base y))
    rw [mul_add,mul_add] at eq
    exact eq
  | t => exact S.atime (base z) (base y)
  | v i => simp [scaledPoint,view,pack,unpack,wire,i.property]
  | _ => simp [scaledPoint,view,pack,unpack,wire]

theorem polynomial (B : Circuit d e) :
    ∃ P : MvPolynomial (Joint I d) ℤ, P.totalDegree ≤ 3 ∧
      ∀ n z, eval z (varying P B.input n) = S.value B n z := by
  obtain ⟨A,ha,he⟩ := Lattice.affine_polynomials
    (fun z : Joint I d → ℤ => pack (S.scaledPoint z)) S.scaled_affine
  obtain ⟨q,hq,eq⟩ := S.adjust_fits (d := d)
  refine ⟨Lattice.substitution A (B.fixed 6) + q,(totalDegree_add _ _).trans
    (max_le ((Lattice.substitution_degree A ha _).trans (fixed_degree _ _))
      (hq.trans (by decide))),fun n z => ?_⟩
  rw [S.expansion,← unpack_pack (S.scaledPoint z) (one _ _ _ _),← form_eval,form_eq]
  simp only [varying,Squares.parameter,map_add,map_sub,map_mul,map_pow,eval_C,eval_X,map_intCast,
    Lattice.substitute_eval,he,eq]
  have hi (a : Entry d) : pack (S.scaledPoint z) (indexLift a) = z (liftIndex a) := by
    simp [scaledPoint,pack,view,unpack,wire,indexLift,liftIndex]
  simp only [hi,Int.cast_id]
  ring

end Readings
end Squares.One
