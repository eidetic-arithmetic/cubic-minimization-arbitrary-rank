import Squares.LinearGrowth

/-!
At a fixed parameter, after excluding descent, singularity is exactly the
existence of a constant integral line. The determinant is executable.
-/
namespace Squares.One.Search
open Polynomial Matrix Filter
variable {I : Type} [Fintype I] [DecidableEq I]

def atInt (G : Matrix I I ℤ[X]) (x : ℤ) := Matrix.of fun i j => eval x (G i j)

omit [DecidableEq I] in
theorem eval_direction (G : Matrix I I ℤ[X]) (x : ℤ) (v : I → ℤ) :
    eval x (pair G (embed v) (embed v)) = v ⬝ᵥ (atInt G x *ᵥ v) := by
  simp only [atInt,Matrix.of_apply,dotProduct,mulVec,pair,embed,eval_finsetSum,eval_mul,
    eval_C,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] in
theorem zero_quad {H : Matrix I I ℤ[X]} {b : I → ℤ[X]} {d x : ℤ}
    (hd : 0 < d) (v : I → ℤ) (h : ∀ t : ℤ, cost H b d x (t • v) = 0) :
    eval x (pair H (embed v) (embed v)) = 0 := by
  have a := h 1
  have e := h (-1)
  rw [cost_multiple] at a e
  exact (mul_eq_zero.mp (show d * eval x (pair H (embed v) (embed v)) = 0 by
    linarith only [a,e])).resolve_left hd.ne'

theorem constant_iff {H : Matrix I I ℤ[X]} {b : I → ℤ[X]} {d x : ℤ}
    (hs : ∀ i j, H i j = H j i) (hd : 0 < d) (hf : ¬ Falls (cost H b d x)) :
    ConstantLine (cost H b d x) ↔ (atInt H x).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v,hv,he⟩
    let G := Matrix.of fun i j => C (eval x (H i j))
    have sy : ∀ i j, G i j = G j i := by
      intro i j; simp only [G,Matrix.of_apply,hs i j]
    have tr (y : ℤ) (w : I → ℤ) :
        eval y (pair G (embed w) (embed w)) = eval x (pair H (embed w) (embed w)) := by
      simp [pair,embed,G,eval_finsetSum]
    have hp : PositiveTail G := by
      apply Eventually.of_forall
      intro y w
      have h : 0 ≤ eval x (pair H (embed w) (embed w)) := by
        by_contra! hn
        exact hn.ne (zero_quad hd w (direction hd w hn.le hf))
      rw [← tr y w] at h
      simpa only [pair,embed,eval_finsetSum,eval_mul,eval_C] using h
    have h0 : pair G (embed v) (embed v) = 0 :=
      poly_ext fun y => by rw [tr,zero_quad hd v he,eval_zero]
    refine ⟨v,hv,?_⟩
    funext i
    have hi := (pair_comm sy (axes i) (embed v)).trans (radical sy hp h0 (axes i))
    simpa [pair,axes,embed,G,eval_finsetSum,atInt,mulVec,dotProduct] using
      congrArg (eval 0) hi
  rintro ⟨v,hv,he⟩
  exact ⟨v,hv,direction hd v (by rw [eval_direction,he,dotProduct_zero]) hf⟩

namespace Family
variable (F : Family I)

def determinant : Curve where
  run x := (Matrix.of (F.row x)).det
  deg := ∑ j, Finset.univ.sup (fun i => (F.G i j).deg)
  ok := by
    refine ⟨F.spec.H.det,?_,?_⟩
    · rw [det_apply']
      apply natDegree_sum_le_of_forall_le
      intro σ _
      rw [← C_eq_intCast]
      apply (natDegree_C_mul_le _ _).trans
      apply (natDegree_prod_le _ _).trans
      exact Finset.sum_le_sum fun i _ => (Classical.choose_spec (F.G (σ i) i).ok).1.trans
        (Finset.le_sup (f := fun j => (F.G j i).deg) (Finset.mem_univ (σ i)))
    intro x
    have m : (evalRingHom x).mapMatrix F.spec.H = Matrix.of (F.row x) := by
      funext i j
      change eval x (F.G i j).poly = F.G i j x
      rw [Curve.eval_poly]
    exact (congrArg Matrix.det m.symm).trans ((evalRingHom x).map_det F.spec.H).symm

theorem determinant_eval (x : ℤ) : F.determinant x = (atInt F.spec.H x).det := by
  rw [show F.determinant x = (Matrix.of (F.row x)).det from rfl]
  congr 1
  funext i j
  simp [row,atInt,spec]

def regular : Decidable (∀ x ≥ 0, F.determinant x ≠ 0) :=
  let test := ((Curve.k 0).lt (F.determinant*F.determinant)).iff
    (q := ∀ x ≥ 0, F.determinant x ≠ 0) (by simp only [Curve.prod_run,Curve.k_run,
      ← pow_two,sq_pos_iff])
  let neg := ((Supply.coded ℤ).some fun x =>
    Seek.check (0 ≤ x ∧ F.determinant x = 0)).iff
    (q := ¬∀ x ≥ 0, F.determinant x ≠ 0) (by simp)
  test.decideBy neg

end Family
end Squares.One.Search
