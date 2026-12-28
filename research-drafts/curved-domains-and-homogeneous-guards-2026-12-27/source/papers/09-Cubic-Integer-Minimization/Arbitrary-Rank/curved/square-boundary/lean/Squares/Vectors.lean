import Squares.Condition

/-!
Finite polynomial lists covering every optimizer for an active block.
Dimension induction uses a separate finite list at every node.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

structure Formula (I : Type) where
  d : ℤ
  pos : 0 < d
  num : I → ℤ[X]

namespace Formula
variable {I : Type}

def Fits (F : Formula I) (x : ℤ) (z : I → ℤ) :=
  ∀ i, F.d*z i = eval x (F.num i)

def zero (I : Type) : Formula I := ⟨1,one_pos,0⟩

variable [DecidableEq I]

def insert (i : I) {D : ℤ} (hD : 0 < D) (p : ℤ[X]) (F : Formula (Rest i)) : Formula I where
  d := D * F.d
  pos := mul_pos hD F.pos
  num := fill i (C F.d * p) (fun j => C D * F.num j)

theorem Fits.insert {i : I} {D x : ℤ} {p : ℤ[X]} {F : Formula (Rest i)} {z : I → ℤ}
    (hz : F.Fits x (cut i z)) (hD : 0 < D) (he : D*z i = eval x p) :
    (Formula.insert i hD p F).Fits x z := by
  intro j
  by_cases h : j = i
  · subst j
    simp only [Formula.insert,fill_at,eval_mul,eval_C,← he]
    ring
  · simp only [Formula.insert,fill,dite_eq_right h,eval_mul,eval_C,← hz ⟨j,h⟩,cut]
    ring

end Formula

variable {K I : Type} [Fintype K] [Fintype I]

def VectorList (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d : ℤ) :=
  ∃ S : Set (Formula I), S.Finite ∧
    ∀ᶠ x in atTop, ∀ z, Optimal G b d x z → ∃ F ∈ S, F.Fits x z


theorem enumerate_step [DecidableEq I] {G : Matrix I I ℤ[X]} (h : Active G)
    (hs : ∀ i j, G i j = G j i) (hp : PositiveTail G) (b : I → ℤ[X]) {d : ℤ} (hd : 0 < d)
    (i : I) (hi : ∀ k, (G k k).natDegree ≤ (G i i).natDegree)
    (sub : ∀ (b' : Rest i → ℤ[X]) (d' : ℤ), 0 < d' → VectorList (minor i G) b' d') :
    VectorList G b d := by
  obtain ⟨D,hD,S,hS,first⟩ := h.coordinate hs hp b hd i hi
  choose T hT last using fun p => sub (revised i G b d D p) (d*D) (mul_pos hd hD)
  let L := fun p => Formula.insert i hD p '' T p
  refine ⟨⋃ p ∈ S, L p, hS.biUnion fun p _ => (hT p).image _, ?_⟩
  have rest : ∀ᶠ x in atTop, ∀ p ∈ S, ∀ w, Optimal (minor i G) (revised i G b d D p)
      (d*D) x w → ∃ F ∈ T p, F.Fits x w := hS.eventually_all.mpr fun p _ => last p
  filter_upwards [first,rest] with x hx hr
  intro z hz
  obtain ⟨p,hp',he⟩ := hx z hz
  obtain ⟨F,hF,fit⟩ := hr p hp' _ (hz.condition hs hd hD i he)
  exact ⟨Formula.insert i hD p F,mem_biUnion hp' (show Formula.insert i hD p F ∈ L p from
    ⟨F,hF,rfl⟩),fit.insert hD he⟩

/-- All optimizer coordinates, with any polynomial linear prices. -/
theorem vector_list {H : Matrix K K ℤ[X]} (hs : ∀ i j, H i j = H j i)
    (hp : PositiveTail H) {I : Type} [Fintype I] (v : I → K → ℤ[X]) (hr : hp.family.size.Reduced v)
    (ha : ∀ i, gram H v i i ≠ 0) (b : I → ℤ[X]) {d : ℤ} (hd : 0 < d) :
    VectorList (gram H v) b d := by
  classical
  cases isEmpty_or_nonempty I with
  | inl emp =>
    exact ⟨{Formula.zero I},finite_singleton _,Eventually.of_forall fun x z _ =>
      ⟨_,mem_singleton _,fun i => isEmptyElim i⟩⟩
  | inr non =>
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => (gram H v i i).natDegree)
      Finset.univ_nonempty
    have a : Active (gram H v) := ⟨gram_rule hp hr,ha⟩
    apply enumerate_step a (gram_symmetric hs v) (hp.transform v) b hd i
      (fun k => hi k (Finset.mem_univ k))
    intro b' d' hd'
    exact vector_list hs hp (cut i v) (hr.principal (· ≠ i)) (fun j => ha j) b' hd'
termination_by Fintype.card I
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := i) (by simp)

end Squares.One
