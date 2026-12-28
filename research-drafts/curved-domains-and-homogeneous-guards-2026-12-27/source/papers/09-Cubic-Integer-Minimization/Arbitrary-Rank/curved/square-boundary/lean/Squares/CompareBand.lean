import Squares.AllFibres
import Squares.Charts

/-!
A finite width and two tail comparisons suffice. For coercivity, each
extra step must also pay at least one unit. A separate argument using
the bottom quadratic rules out a flat free lattice at any higher point.
-/

namespace Squares.One.Search
open Polynomial Set Sheet Cubic
variable {I : Type} [Fintype I] {strict : Bool} {F : Sheet I} {s : ℤ[X]} {D N : ℤ}

def toll (strict : Bool) : ℤ := if strict then 1 else 0

def Moves (strict : Bool) (F : Sheet I) (s : ℤ[X]) (D x : ℤ) :=
  ∀ t ≥ eval x s, ∀ v, ∃ u w k, (x,u) ∈ band s D ∧ 0 ≤ k ∧ t = u+D*k ∧
    F.val (x,u) w + toll strict*k ≤ F.val (x,t) v

structure Comparison (strict : Bool) (F : Sheet I) (s : ℤ[X]) (D N : ℤ) : Prop where
  width : 0 < D
  bottom : Clean strict F (band s D)
  early : Clean strict F (⋃ x ∈ Icc (-N) N, column s x)
  shift : ∀ x ∉ Icc (-N) N, Moves strict F s D x

namespace Comparison
variable (h : Comparison strict F s D N)
include h

theorem nonneg : ∀ b ∈ epi s, ∀ v, 0 ≤ F.val b v := by
  rintro ⟨x,t⟩ ht v
  by_cases hx : x ∈ Icc (-N) N
  · exact h.early.1 _ (mem_biUnion hx ⟨ht,rfl⟩) v
  obtain ⟨u,w,k,hu,hk,_,le⟩ := h.shift x hx t ht v
  have htoll : 0 ≤ toll strict := by simp [toll]; split <;> decide
  exact (add_nonneg (h.bottom.1 _ hu w) (mul_nonneg htoll hk)).trans le

theorem graph : Clean strict F (Sheet.graph s) := by
  apply h.bottom.subset
  rintro ⟨x,t⟩ ht
  change t = eval x s at ht
  exact (mem_band s).mpr ⟨ht.ge,by have := h.width; omega⟩

theorem proper (k : strict = true)
    (fib : ∀ x t : ℤ, eval x s ≤ t → ∀ m, {z | F.val (x,t) z ≤ m}.Finite) :
    F.Coercive (epi s) := by
  intro m
  let part (x t : ℤ) := (fun v => ((x,t),v)) '' {v | F.val (x,t) v ≤ m}
  let blocks (x : ℤ) := ⋃ t ∈ Icc (eval x s) (eval x s + D*(m+1)), part x t
  have finite (x) : (blocks x).Finite :=
    (finite_Icc _ _).biUnion (t := part x) fun t ht => (fib x t ht.1 m).image _
  have all := ((h.bottom.2 k).finite_abscissas m).biUnion (t := blocks) (fun x _ => finite x)
  apply ((h.early.2 k m).union all).subset
  rintro ⟨⟨x,t⟩,v⟩ ⟨ht,hv⟩
  by_cases hx : x ∈ Icc (-N) N
  · exact Or.inl ⟨mem_biUnion hx ⟨ht,rfl⟩,hv⟩
  obtain ⟨u,w,r,hu,hr,e,le⟩ := h.shift x hx t ht v
  have a := le.trans hv
  have p := h.bottom.1 _ hu w
  rw [k,show toll true = 1 by rfl,one_mul] at a
  have b : Occurs F (band s D) m x := ⟨u,hu,w,by omega⟩
  have d := mul_le_mul_of_nonneg_left (show r ≤ m by omega) h.width.le
  have u' := ((mem_band s).mp hu).2
  have t' : t ≤ eval x s + D*(m+1) := by rw [mul_add,mul_one]; omega
  exact Or.inr (mem_biUnion b (mem_biUnion (show t ∈ Icc _ _ from ⟨ht,t'⟩) ⟨v,hv,rfl⟩))

end Comparison

variable [DecidableEq I] {f : Objective I}

theorem compare_clean {a : Core f} (h : Comparison strict (sheet a) s D N) :
    Clean strict (sheet a) (epi s) := by
  obtain ⟨P,d,g⟩ := a.grid
  exact ⟨h.nonneg,fun k => h.proper k (g.fibres ⟨0,h.nonneg⟩ (h.graph.2 k))⟩

end Squares.One.Search
