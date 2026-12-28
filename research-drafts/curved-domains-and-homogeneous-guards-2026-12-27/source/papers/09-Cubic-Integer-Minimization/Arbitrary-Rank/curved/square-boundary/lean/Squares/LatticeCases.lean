import Squares.Sheet

/-!
Statements on the actual lattice coordinates. The proof interface uses
lower bounds so that the empty domain is included and finite unions compose.
-/
noncomputable section
namespace Squares.One.Lattice
open Polynomial Filter Set
variable {J : Type} (D : Set (J → ℤ)) (f : (J → ℤ) → ℤ)

def Bounded := ∃ m : ℤ, ∀ z ∈ D, m ≤ f z
def Unbounded := ∀ m : ℤ, ∃ z ∈ D, f z < m
def Minimum := ∃ a ∈ D, ∀ z ∈ D, f a ≤ f z
def Coercive := ∀ m, {z ∈ D | f z ≤ m}.Finite
def Descent :=
  ∃ v : J → ℤ[X], (∀ n ≥ 0, evalVec n v ∈ D) ∧
    ∀ m, ∀ᶠ n in atTop, f (evalVec n v) < m
def Flat :=
  ∃ (v : J → ℤ[X]) (c : ℤ), Function.Injective (fun n => evalVec n v) ∧
    ∀ n ≥ 0, evalVec n v ∈ D ∧ f (evalVec n v) = c

structure Resolved : Prop where
  lower : ¬ Descent D f → Bounded D f
  finite : ¬ Descent D f → ¬ Flat D f → Coercive D f

variable {D f} {E : Set (J → ℤ)}

theorem Descent.unbounded (h : Descent D f) : Unbounded D f := by
  obtain ⟨v,hv,he⟩ := h
  intro m
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop 0).and (he m)).exists
  exact ⟨_,hv n hn,h⟩

theorem Bounded.minimum (h : Bounded D f) (hne : D.Nonempty) : Minimum D f := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨a,ha⟩ := hne
  have bd : ∃ m, ∀ c ∈ f '' D, m ≤ c := by
    refine ⟨m,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hm v hv
  obtain ⟨_,⟨b,hb,rfl⟩,h⟩ :=
    Int.exists_least_of_bdd (P := fun c => c ∈ f '' D) bd ⟨_,a,ha,rfl⟩
  exact ⟨b,hb,fun v hv => h _ ⟨v,hv,rfl⟩⟩

theorem Bounded.excludes (h : Bounded D f) : ¬ Unbounded D f := by
  obtain ⟨m,hm⟩ := h
  intro k
  obtain ⟨v,hv,he⟩ := k m
  exact he.not_ge (hm v hv)

theorem Coercive.bounded (h : Coercive D f) : Bounded D f := by
  obtain ⟨m,hm⟩ := bddBelow_def.mp ((h 0).image f).bddBelow
  refine ⟨min m 0,fun v hv => ?_⟩
  rcases le_total (f v) 0 with he|he
  · exact (min_le_left _ _).trans (hm _ ⟨v,⟨hv,he⟩,rfl⟩)
  exact (min_le_right _ _).trans he

theorem Flat.infinite (h : Flat D f) : ¬ Coercive D f := by
  obtain ⟨v,c,hi,hv⟩ := h
  intro hc
  have fin : (Ici (0 : ℤ)).Finite := Finite.of_injOn (f := fun t => evalVec t v)
    (t := {z ∈ D | f z ≤ c}) (fun n hn => ⟨(hv n hn).1,(hv n hn).2.le⟩) hi.injOn (hc c)
  obtain ⟨k,hk⟩ := bddAbove_def.mp fin.bddAbove
  have := hk (max 0 (k+1)) (le_max_left (0 : ℤ) (k+1))
  omega

theorem Descent.resolved (h : Descent D f) : Resolved D f :=
  ⟨fun he => False.elim (he h),fun he => False.elim (he h)⟩

theorem Resolved.unbounded_iff (h : Resolved D f) : Unbounded D f ↔ Descent D f := by
  refine ⟨fun hu => ?_,Descent.unbounded⟩
  by_contra he
  exact (h.lower he).excludes hu

theorem Resolved.coercive_iff (h : Resolved D f) :
    Coercive D f ↔ ¬ Descent D f ∧ ¬ Flat D f :=
  ⟨fun hc => ⟨fun he => hc.bounded.excludes he.unbounded,fun hf => hf.infinite hc⟩,
    fun p => h.finite p.1 p.2⟩

theorem Resolved.cases (h : Resolved D f) (hne : D.Nonempty) :
    (Unbounded D f ∧ Descent D f) ∨ (Minimum D f ∧ Flat D f ∧ ¬ Coercive D f) ∨
      (Minimum D f ∧ Coercive D f) := by
  by_cases he : Descent D f
  · exact Or.inl ⟨he.unbounded,he⟩
  have hm := (h.lower he).minimum hne
  by_cases hf : Flat D f
  · exact Or.inr (Or.inl ⟨hm,hf,hf.infinite⟩)
  exact Or.inr (Or.inr ⟨hm,h.finite he hf⟩)

end Squares.One.Lattice
