import Squares.Gate

/-!
After the first parameter M each residue may use its own period D.
One strip per initial parameter in [M,M+D) suffices. Coverage follows
from a polynomial identity with a fixed nonzero index.
-/

namespace Squares.One.Search.Family
open Curve Polynomial Filter
variable {I : Type} [Fintype I] [DecidableEq I] (F : Family I)

def Layers (M : ℤ) :=
  ∃ (n : ℤ) (v w : I → I → Curve), n ≠ 0 ∧ Inverse n (frame v) (frame w) ∧
    ∀ r : Residue I n, ∃ D : ℤ, 0 < D ∧ ∀ a : Set.Ico M (M+D),
      ((F.grid v (asVector r)).onLine (k a + k D*var)).Reduce

theorem Layers.sound {M : ℤ} (h : F.Layers M) : F.Low M := by
  obtain ⟨n,v,w,hn,hw,rules⟩ := h
  have cover := (inverse_iff n (frame v)).mp ⟨frame w,hw⟩
  intro x hx z
  obtain ⟨r,y,hr,hy⟩ := cover.residues hn x z
  let a : Residue I n := fun j => ⟨r j,(hr j).1,(hr j).2.le⟩
  obtain ⟨D,hD,all⟩ := rules a
  let t := (x-M)/D
  have ht : 0 ≤ t := Int.ediv_nonneg (by omega) hD.le
  have e := Int.emod_add_mul_ediv (x-M) D
  let u : Set.Ico M (M+D) := ⟨M+(x-M)%D,by
    have := Int.emod_nonneg (x-M) hD.ne'
    have := Int.emod_lt_of_pos (x-M) hD
    exact ⟨by omega,by omega⟩⟩
  have hu : (u:ℤ)+D*t = x := by change M+(x-M)%D + D*((x-M)/D) = x; omega
  have lo := (all u).sound _ t ht y
  rw [onLine_val,plus_run,k_run,prod_run,k_run,var_run,hu,grid_val] at lo
  exact (show z = atGrid (asVector a) (frame v) x y from funext hy) ▸ lo

theorem rule_reduce {a D : ℤ} (h : (F.onLine (k a + k D*var)).Good)
    (r : Rule F.spec.H F.spec.b a D) :
    (F.onLine (k a + k D*var)).Reduce := by
  obtain ⟨i,B,A,p,u,hb,rule⟩ := r
  refine reduce_of_good _ i B (ofPoly A) (ofPoly p) (fun j => ofPoly (u j)) h hb ?_
  simpa only [spec,Gate,Null,Test,evalVec,matrixAt,row,priceAt,Matrix.of_apply,eval_poly,
    ofPoly_run,onLine,subst_run,plus_run,prod_run,k_run,var_run] using rule

theorem layers_late [Nonempty I] (h : ∀ᶠ x in atTop, ∀ z, 0 ≤ F.val x z) :
    ∀ᶠ M in atTop, F.Layers M := by
  have bd : ∀ᶠ x in atTop, ∃ m, ∀ z, m ≤ cost F.spec.H F.spec.b 1 x z := by
    filter_upwards [h] with x hx
    refine ⟨-eval x F.spec.c,fun z => ?_⟩
    have hz := hx z
    rw [← spec_val,Problem.val,show F.spec.d = 1 from rfl] at hz
    linarith
  obtain ⟨n,v,w,hne,hw,rules⟩ := covers_late F.spec.symm bd
  let V := fun i j => ofPoly (v i j)
  let W := fun i j => ofPoly (w i j)
  have ev : frame V = v := by funext i j; simp [frame,V]
  have ew : frame W = w := by funext i j; simp [frame,W]
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  filter_upwards [rules,eventually_ge_atTop M] with N hn hn'
  refine ⟨n,V,W,hne,by rwa [ev,ew],fun r => ?_⟩
  obtain ⟨D,hD,t⟩ := hn r
  refine ⟨D,hD,fun a => rule_reduce _ ?_ ?_⟩
  · intro x hx y
    rw [onLine_val,grid_val,plus_run,k_run,prod_run,k_run,var_run]
    exact hM _ (hn'.trans (a.property.1.trans
      (le_add_of_nonneg_right (mul_nonneg hD.le hx)))) _
  · rw [grid_H,grid_b,ev]
    exact t a a.property.1

def inverseTrial (n : ℤ) (v w : I → I → Curve) :
    Seek (Inverse n (frame v) (frame w)) :=
  (Seek.all fun i => Seek.all fun j =>
    (total fun r => w i r * v r j).eq (if i=j then k n else k 0)).iff (by
    constructor
    · intro h i j
      apply poly_ext
      intro x
      simpa only [frame,eval_finsetSum,eval_mul,eval_poly,apply_ite (eval x),eval_C,eval_zero,
        total_run,prod_run,apply_ite Curve.run,ite_apply,k_run] using h i j x
    intro h i j x
    simpa only [frame,eval_finsetSum,eval_mul,eval_poly,apply_ite (eval x),eval_C,eval_zero,
      total_run,prod_run,apply_ite Curve.run,ite_apply,k_run] using congrArg (eval x) (h i j))

def seekLayers (smaller : ∀ i : I, ∀ G : Family (Rest i), Seek G.Good) (M : ℤ) :
    Seek (F.Layers M) :=
  (Supply.coded ℤ).some fun n => ((book.vec I).vec I).some fun v =>
    ((book.vec I).vec I).some fun w => (Seek.check (n ≠ 0)).both
      ((inverseTrial n v w).both (Seek.all fun r : Residue I n =>
        (Supply.coded ℤ).some fun D => (Seek.check (0 < D)).both
          (Seek.all fun a : Set.Ico M (M+D) =>
            ((F.grid v (asVector r)).onLine (k a+k D*var)).seekReduce smaller)))

end Squares.One.Search.Family
