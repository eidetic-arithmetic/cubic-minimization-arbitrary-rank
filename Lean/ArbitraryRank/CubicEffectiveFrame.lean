import CubicCoordinates
import CubicFrameLift
import CubicRealLevels

/-! Effective short frames on the integer lattice. The only program requested here outputs the numerical constant and the exceptional hyperplanes. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

namespace Frames

def row (D : Dialect) (k i : ℕ) : Form (Index k) :=
  ∑ j, D.coeff (fieldAt i (col j)) • coord j

theorem eval (k i) (x : Space (Index k)) :
    row D k i x = ∑ j, D.coeff (fieldAt i (col j)) * x j := by
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply,coord_apply,smul_eq_mul]

theorem alg (k i) : AlgL (row D k i) := by
  intro x hx
  rw [eval]
  exact Alg.sum fun j _ => (D.alg _).mul (hx j)

theorem all (D : Dialect) (k) {l : Form (Index k)} (h : AlgL l) : ∃ i, row D k i = l := by
  choose a ha using fun j => D.all _ (h (unitV_alg j))
  refine ⟨arrayCode fun j => a (finSuccEquiv k j),LinearMap.ext fun x => ?_⟩
  rw [eval,Form.expand]
  exact Finset.sum_congr rfl fun i _ => by simp [col,ha,mul_comm]

def normal (k i : ℕ) := RCF.Level.row (ι := Index k) fun j => integer (fieldAt i (col j))
def exceptions (k : ℕ) (l : List ℕ) := l.map (normal k)

/-- Given the first r+1 algebraic rows in dimension k+1, output the
constant and a finite list of distinct nonzero integer normal vectors.
Only the spatial subspace needs independent approximating columns. -/
structure Effective (D : Dialect) where
  table : ℕ → ℕ → ℕ × List ℕ
  computes : Computable₂ table
  positive : ∀ k r, 1 ≤ (table k r).1
  nodup : ∀ k r, (exceptions k (table k r).2).Nodup
  proper : ∀ k r, ∀ a ∈ exceptions k (table k r).2, a ≠ 0
  columns : ∀ k r (x : Space (Fin k)), ZedV x →
    (∀ a ∈ exceptions k (table k r).2, a (aff x) ≠ 0) →
    ∃ P : Op (Fin k), ZMap P ∧ Function.Injective P ∧
      ∀ i ≤ r, ∀ j, |row D k i (hor (P (unitV j)))| ^ ((r+1)*2) ≤
        ((table k r).1:ℝ*) * gauge (aff x) * |row D k i (aff x)| ^ ((r+1)*2)

namespace Effective
variable (F : Effective D)

def atlas : FrameAtlas := fun k =>
  ⟨row D k,alg _,fun {_} => all D k,fun r => (exceptions k (F.table k r).2).toFinset,
    by
      intro r l hl
      have hh := List.mem_toFinset.mp hl
      refine ⟨?_,F.proper _ _ _ hh⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
      exact (RCF.Level.int _).rat,
    fun r => (F.table k r).1⟩

theorem count (k r) : ((F.atlas k).avoid r).card = (F.table k r).2.length := by
  change (exceptions k (F.table k r).2).toFinset.card = _
  rw [List.toFinset_card_of_nodup (F.nodup k r),exceptions,List.length_map]

theorem lattice : F.atlas.Lattice := by
  intro k r v ht hv hc
  have hx : v = aff (spatial v) := by
    conv => lhs;rw [← pack_spatial v,ht]
    rfl
  obtain ⟨P,hp,hi,hs⟩ := F.columns k r (spatial v) (fun i => hv (some i))
    (fun a h => by rw [← hx];exact hc a (List.mem_toFinset.mpr h))
  let X := mat (FrameLift.augment (spatial v) P)
  refine ⟨X,FrameLift.lattice (fun i => hv (some i)) hp,?_,?_⟩
  · unfold X
    rw [lin_mat]
    exact FrameLift.injective _ hi
  intro i hi j
  have hh := FrameLift.lift (l := row D k i) (F.positive k r) (hs i hi) j
  rw [← hx] at hh
  exact hh

end Effective
end Frames

#print axioms Frames.all
#print axioms Frames.Effective.lattice
end CubicMin.Machine
