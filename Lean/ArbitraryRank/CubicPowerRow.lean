import CubicExponential

/-! Exponential sums with algebraic coefficients and integral
characters. All variable arguments are logarithmic coordinates. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open scoped Classical

structure PowerRow (ι : Type) [Fintype ι] where
  I : Type
  [finite : Fintype I]
  a : I → ℝ*
  l : I → Form ι
  alg : ∀ i, Alg (a i)
  int : ∀ i, IntL (l i)

attribute [instance] PowerRow.finite

namespace PowerRow
variable {ι : Type} [Fintype ι] (r : PowerRow ι)
  {x y v : Space ι} {u : ℕ → Space ι} {W : Submodule ℝ* (Space ι)}

def term (x : Space ι) (i : r.I) := r.a i * exponential (r.l i x)
def eval (x : Space ι) := ∑ i, r.term x i
def Avoids (W : Submodule ℝ* (Space ι)) : Prop := ∀ i, W ≤ LinearMap.ker (r.l i)
def Separated (W : Submodule ℝ* (Space ι)) : Prop :=
  ∀ i j, i ≠ j → ∃ x ∈ W, r.l i x ≠ r.l j x

def Regular (x : Space ι) : Prop :=
  ∀ s : Finset r.I, s.Nonempty → ∑ i ∈ s, r.term x i ≠ 0

def highest (v : Space ι) : Finset r.I :=
  Finset.univ.filter fun i => ∀ j, r.l j v ≤ r.l i v

theorem highest_iff {i} : i ∈ r.highest v ↔ ∀ j, r.l j v ≤ r.l i v := by simp [highest]

theorem top_exists (h : Nonempty r.I) (v) : (r.highest v).Nonempty := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => r.l j v)
    (Finset.univ_nonempty_iff.mpr h)
  exact ⟨i,r.highest_iff.mpr fun j => hi _ (Finset.mem_univ j)⟩

def leading (v : Space ι) : PowerRow ι where
  I := r.I
  a i := if i ∈ r.highest v then r.a i else 0
  l := r.l
  alg i := by split;exact r.alg i;exact Alg.zero
  int := r.int

theorem leading_eval (v x) :
    (r.leading v).eval x = ∑ i ∈ r.highest v, r.term x i := by
  change ∑ i : r.I, (if i ∈ r.highest v then r.a i else 0) * exponential (r.l i x) = _
  simp only [ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,term]

theorem avoid_add (h : r.Avoids W) (hy : y ∈ W) (x) : r.eval (x+y) = r.eval x := by
  unfold eval
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term,term,map_add,LinearMap.mem_ker.mp (h i hy),add_zero]

theorem track (hu : TrackV u x) : Track (fun n => r.eval (u n)) (r.eval x) :=
  Track.sum (u := fun n => r.term (u n)) fun i _ =>
    (r.alg i).std.track.mul ((r.int i).rat.std.onTrack hu).exponential

#print axioms track
end PowerRow
end CubicMin
