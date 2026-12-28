import Squares.Global

/-!
Integer sheets with quadratic fibres. Substitution of polynomial base coordinates
produces a polynomially parametrized quadratic. Regions refer only to the base.
A flat path is injective and lives at one cost, which need not be the minimum.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

structure Sheet (I : Type) [Fintype I] where
  val : ℤ × ℤ → (I → ℤ) → ℤ
  slice : ∀ p q : ℤ[X], ∃ Q : Problem I, ∀ n v,
    Q.val n v = val (eval n p,eval n q) v

namespace Sheet
variable {I : Type} [Fintype I] (F : Sheet I)

abbrev Region := Set (ℤ × ℤ)
def path (p q : ℤ[X]) (v : I → ℤ[X]) (n : ℤ) :=
  ((eval n p,eval n q),evalVec n v)

def Unbounded (R : Region) := ∀ m : ℤ, ∃ b ∈ R, ∃ v, F.val b v < m
def Bounded (R : Region) := ∃ m : ℤ, ∀ b ∈ R, ∀ v, m ≤ F.val b v
def Attained (R : Region) := ∃ a ∈ R, ∃ u, ∀ b ∈ R, ∀ v, F.val a u ≤ F.val b v
def low (R : Region) (m : ℤ) :=
  {z : (ℤ × ℤ) × (I → ℤ) | z.1 ∈ R ∧ F.val z.1 z.2 ≤ m}
def Coercive (R : Region) := ∀ m, (F.low R m).Finite
def Escapes (R : Region) :=
  ∃ (p q : ℤ[X]) (v : I → ℤ[X]), (∀ n ≥ 0, (eval n p,eval n q) ∈ R) ∧
    ∀ m, ∀ᶠ n in atTop, F.val (eval n p,eval n q) (evalVec n v) < m
def Flat (R : Region) :=
  ∃ (p q : ℤ[X]) (v : I → ℤ[X]) (m : ℤ), Function.Injective (path p q v) ∧
    ∀ n ≥ 0, (eval n p,eval n q) ∈ R ∧ F.val (eval n p,eval n q) (evalVec n v) = m

structure Regular (R : Region) : Prop where
  lower : ¬ F.Escapes R → F.Bounded R
  finite : ¬ F.Escapes R → ¬ F.Flat R → F.Coercive R

variable {F} {R S : Region}

theorem Escapes.mono (h : F.Escapes R) (sub : R ⊆ S) : F.Escapes S := by
  obtain ⟨p,q,v,hv,he⟩ := h
  exact ⟨p,q,v,fun n hn => sub (hv n hn),he⟩

theorem Flat.mono (h : F.Flat R) (sub : R ⊆ S) : F.Flat S := by
  obtain ⟨p,q,v,m,hi,he⟩ := h
  exact ⟨p,q,v,m,hi,fun n hn => ⟨sub (he n hn).1,(he n hn).2⟩⟩

theorem Escapes.unbounded (h : F.Escapes R) : F.Unbounded R := by
  obtain ⟨p,q,v,hv,he⟩ := h
  intro m
  obtain ⟨n,hn,hm⟩ := ((eventually_ge_atTop 0).and (he m)).exists
  exact ⟨_,hv n hn,_,hm⟩

theorem Flat.not_coercive (h : F.Flat R) : ¬ F.Coercive R := by
  obtain ⟨p,q,v,m,hi,he⟩ := h
  intro hc
  have fin : (Ici (0 : ℤ)).Finite := Finite.of_injOn (f := path p q v)
    (t := F.low R m) (fun n hn => ⟨(he n hn).1,(he n hn).2.le⟩) hi.injOn (hc m)
  obtain ⟨k,hk⟩ := bddAbove_def.mp fin.bddAbove
  have := hk (max 0 (k+1)) (le_max_left (0 : ℤ) (k+1))
  omega

theorem Bounded.not_unbounded (h : F.Bounded R) : ¬ F.Unbounded R := by
  obtain ⟨m,hm⟩ := h
  intro bad
  obtain ⟨b,hb,v,hv⟩ := bad m
  exact hv.not_ge (hm b hb v)

theorem Coercive.bounded (h : F.Coercive R) : F.Bounded R := by
  obtain ⟨k,hk⟩ := bddBelow_def.mp (((h 0).image (fun z => F.val z.1 z.2)).bddBelow)
  refine ⟨min k 0,fun b hb v => ?_⟩
  rcases le_total (F.val b v) 0 with hl | hr
  · exact (min_le_left _ _).trans (hk _ ⟨(b,v),⟨hb,hl⟩,rfl⟩)
  exact (min_le_right _ _).trans hr

theorem Bounded.attained (h : F.Bounded R) (hne : R.Nonempty) : F.Attained R := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨a,ha⟩ := hne
  let V := fun c => ∃ b ∈ R, ∃ v, F.val b v = c
  have bd : ∃ k, ∀ c, V c → k ≤ c := by
    refine ⟨m,?_⟩
    rintro _ ⟨b,hb,v,rfl⟩
    exact hm b hb v
  obtain ⟨_,⟨b,hb,v,rfl⟩,hh⟩ := Int.exists_least_of_bdd bd ⟨_,a,ha,0,rfl⟩
  exact ⟨b,hb,v,fun c hc w => hh _ ⟨c,hc,w,rfl⟩⟩

theorem Regular.unbounded_iff (r : F.Regular R) : F.Unbounded R ↔ F.Escapes R := by
  refine ⟨fun h => ?_,Escapes.unbounded⟩
  by_contra he
  exact (r.lower he).not_unbounded h

theorem Regular.coercive_iff (r : F.Regular R) :
    F.Coercive R ↔ ¬ F.Escapes R ∧ ¬ F.Flat R :=
  ⟨fun h => ⟨fun he => h.bounded.not_unbounded he.unbounded,
    fun hf => hf.not_coercive h⟩,fun h => r.finite h.1 h.2⟩

theorem Regular.trichotomy (r : F.Regular R) (hne : R.Nonempty) :
    (F.Unbounded R ∧ F.Escapes R) ∨
      (F.Attained R ∧ F.Flat R ∧ ¬ F.Coercive R) ∨
      (F.Attained R ∧ F.Coercive R) := by
  by_cases he : F.Escapes R
  · exact Or.inl ⟨he.unbounded,he⟩
  have h := (r.lower he).attained hne
  by_cases hf : F.Flat R
  · exact Or.inr (Or.inl ⟨h,hf,hf.not_coercive⟩)
  exact Or.inr (Or.inr ⟨h,r.finite he hf⟩)

end Sheet
end Squares.One
