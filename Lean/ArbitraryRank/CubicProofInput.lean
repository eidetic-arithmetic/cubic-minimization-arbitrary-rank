import CubicProofBracket
import CubicRankProgram

/-! A hidden logarithm map on a coded matrix. Only the codes m and a may enter the verifier. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {D : Dialect} {A B : Context}

structure Data (D : Dialect) (A : Context) where
  m : A → ℕ
  a : A → ℕ
  hm : Knows A m
  ha : Knows A a
  M : (p : A) → Op (Fin (m p))
  hd : ∀ p, Displays (array D (m p) (m p) (a p)) (M p)
  hl : ∀ p, LogEntries (M p)

namespace Data
variable (q : Data D A)

def pull (j : Pull D B A) : Data D B :=
  ⟨_,_,j.known q.hm,j.known q.ha,fun p => q.M (j p),fun p => q.hd (j p),fun p => q.hl (j p)⟩

def axes := Shape.fin q.hm
def entries := q.axes.prod q.axes

theorem coefficient {i k : (p : A) → Fin (q.m p)} (hi : Idx i) (hk : Idx k) :
    Expr D A (fun p => exponential (q.M p (unitV (k p)) (i p))) :=
  (arrayExpr (D := D) (i := i) (t := k) q.ha hi hk).congr fun p => (q.hd p _ _).symm

theorem column {k : (p : A) → Fin (q.m p)} (hk : Idx k) :
    Vector D q.axes (fun p => exponentiate (q.M p (unitV (k p)))) := by
  intro B j i hi
  exact (q.pull j).coefficient (i := i) (k := fun p => k (j p)) hi (j.known hk)

end Data

theorem display_entry {ι : Type} [Fintype ι] {M : Op ι} {X : ι → ι → ℝ*}
    (h : Displays X M) (ha : ∀ i j, Alg (X i j)) (hm : StdMap M) : LogEntries M := by
  intro i
  refine ⟨_,(hm.mat i).symm,?_⟩
  rw [← exponential_real,show (↑(ArchimedeanClass.stdPart (mat M i)) : ℝ*) = mat M i from hm.mat i]
  change Alg (exponential (M (unitV i.2) i.1))
  rw [h]
  exact ha _ _

#print axioms Data.coefficient
#print axioms Data.column
#print axioms display_entry
end CubicMin.Machine.Powers
