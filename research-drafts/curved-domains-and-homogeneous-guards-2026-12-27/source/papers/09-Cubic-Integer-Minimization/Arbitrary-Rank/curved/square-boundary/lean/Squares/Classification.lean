import Squares.Rank
import Squares.Scale

/-!
The rational trichotomy in lattice coordinates. Rank and drift are
tested after the affine substitution, also when it lowers the rank.
-/
noncomputable section
namespace Squares.One.Guard
open Set MvPolynomial Squares.One.Lattice
variable {I K : Type}

def Easy (Q : Guard I) (bd : Bool) : Prop :=
  (Q.region bd = ∅) ∨ (∀ v, Q.A v = 0 → Q.b v = 0) ∨ Module.finrank ℚ Q.A.range ≤ 1

theorem classification [Fintype I] (Q : Guard I) (f : MvPolynomial I ℚ)
    (hf : f.totalDegree ≤ 3) (bd : Bool) (easy : Q.Easy bd) :
    RationalCost.Exact (Q.region bd) (fun z => eval (castGrid z) f) := by
  obtain ⟨d,hd,p,hp,he⟩ := clear_objective f
  have scale : RationalCost.Scale (d : ℚ) (fun z => eval (castGrid z) f) (fun z => eval z p) :=
    ⟨by positivity,he⟩
  exact scale.exact (Q.resolved p (hp.trans hf) bd easy)

variable (Q : Guard K) (o : K → ℚ) (L : (I → ℚ) →ₗ[ℚ] (K → ℚ))

def pull : Guard I where
  A := Q.A.compl₁₂ L L
  b := (Q.b + (2 : ℚ) • Q.A o).comp L
  c := Q.val o
  sym := fun x y => Q.sym (L x) (L y)
  psd := fun x => Q.psd (L x)

theorem pull_val (z : I → ℚ) : (Q.pull o L).val z = Q.val (o+L z) := by
  change Q.A (L z) (L z) + (Q.b (L z) + 2*Q.A o (L z)) + Q.val o = _
  simp only [val,map_add,LinearMap.add_apply,Q.sym o (L z)]
  ring

variable [Fintype I]

theorem pull_cost (f : MvPolynomial K ℚ) :
    ∃ p : MvPolynomial I ℚ, p.totalDegree ≤ f.totalDegree ∧
      ∀ v, eval v p = eval (o+L v) f := by
  classical
  let e := fun i : I => (Pi.single i 1 : I → ℚ)
  let A := fun j => C (o j) + ∑ i, C (L (e i) j) * X i
  refine ⟨substitution A f,substitution_degree A (fun j => ?_) _,fun v => ?_⟩
  · apply (totalDegree_add _ _).trans
    refine max_le (by rw [totalDegree_C]; decide) (totalDegree_finsetSum_le ?_)
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  rw [substitute_eval]
  suffices point A v = o+L v by rw [this]
  funext j
  have eq : ∑ i, (v i) • e i = v := by
    simp only [e,← Pi.single_smul]
    simpa using Finset.univ_sum_single v
  have expand : (∑ i, L (e i) j * v i) = L v j := by
    conv_rhs => rw [← eq]
    rw [map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  simp only [point,A,map_add,map_sum,map_mul,eval_C,eval_X,Pi.add_apply,expand]

/-- Coordinates are the integer lattice parameters. With full column rank
they label the points of the affine lattice bijectively. -/
theorem affine_classification (f : MvPolynomial K ℚ) (hf : f.totalDegree ≤ 3)
    (bd : Bool) (easy : (Q.pull o L).Easy bd) :
    RationalCost.Exact {z : I → ℤ | if bd then Q.val (o+L (castGrid z)) = 0
      else Q.val (o+L (castGrid z)) ≤ 0} (fun z => eval (o+L (castGrid z)) f) := by
  obtain ⟨p,hp,he⟩ := pull_cost o L f
  simpa only [region,pull_val,he] using
    (Q.pull o L).classification p (hp.trans hf) bd easy

end Squares.One.Guard
