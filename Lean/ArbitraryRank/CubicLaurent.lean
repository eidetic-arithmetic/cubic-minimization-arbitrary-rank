import CubicCharacters
import CubicRealPower

/-! Compile Laurent signs to the real language. The elimination
interface returns ordinary disjunctive normal form with like monomials
collected. It has no lattice or logarithm arguments. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι Γ : Type} [Fintype ι] {x : Space Γ → Space ι}

def PowerRow.laurent (r : PowerRow ι) (y : Space ι) : ℝ* :=
  ∑ i, r.a i * character (r.l i) (r.int i) y

def PowerSystem.polynomial (s : PowerSystem ι) (y : Space ι) : Prop :=
  ∀ j, if s.strict j then 0 < (s.row j).laurent y else (s.row j).laurent y = 0

theorem PowerSystem.polynomial_exp (s : PowerSystem ι) (y : Space ι) :
    s.polynomial (exponentiate y) ↔ s.Pass y := by
  simp only [polynomial,Pass,PowerRow.laurent,character_exp,PowerRow.eval,PowerRow.term]

namespace RCF

structure NormalForm (p : Formula ι) where
  K : Type
  [finite : Fintype K]
  clause : K → PowerSystem ι
  full : ∀ k j, Nonempty ((clause k).row j).I
  coeff : ∀ k j i, ((clause k).row j).a i ≠ 0
  distinct : ∀ k j, Function.Injective ((clause k).row j).l
  spec : ∀ y, StdV y → (p.holds y ↔ ∃ k, (clause k).polynomial y)

attribute [instance] NormalForm.finite

structure Elimination extends Decision where
  eliminate : {ι : Type} → [Fintype ι] → (p : Formula ι) → NormalForm p

namespace Expr

def zpow {f : Space Γ → ℝ*} (a : Expr f) (n : ℤ) : Expr fun u => f u ^ n := by
  cases n with
  | ofNat k => exact (a.pow k).congr fun _ => by simp
  | negSucc k =>
    exact (one.div (a.pow (k+1))).congr fun _ => by
      rw [Int.negSucc_eq,← Nat.cast_succ,zpow_neg,zpow_natCast,one_div]

def listProd {f : ι → Space Γ → ℝ*} (a : ∀ i, Expr (f i)) (s : List ι) :
    Expr fun u => (s.map fun i => f i u).prod :=
  match s with
  | [] => one
  | i :: t => (a i).mul (listProd a t)

def prod {f : ι → Space Γ → ℝ*} (a : ∀ i, Expr (f i)) :
    Expr fun u => ∏ i, f i u :=
  (listProd a Finset.univ.toList).congr fun _ => by rw [Finset.prod_map_toList]

end Expr
namespace Tuple

def characterAt (a : Tuple x) {l} (hl : IntL l) : Expr fun u => character l hl (x u) :=
  Expr.prod fun i => (a.get i).zpow (hl i).choose

def laurent (a : Tuple x) (r : PowerRow ι) : Expr fun u => r.laurent (x u) :=
  Expr.sum fun i => (Expr.lit (r.alg i)).mul (a.characterAt (r.int i))

def polynomial (a : Tuple x) (s : PowerSystem ι) : Check fun u => s.polynomial (x u) := by
  unfold PowerSystem.polynomial
  apply Check.each
  intro j
  by_cases h : s.strict j = true
  · simp only [h,ite_true]
    exact Expr.zero.lt (a.laurent (s.row j))
  · simp only [h]
    exact (a.laurent (s.row j)).eq Expr.zero

end Tuple
#print axioms Tuple.polynomial
end RCF
end CubicMin
