import Squares.LatticeCases

/-!
Closure under finite union and injective polynomial images. There need
be no feasible point in a piece.
-/
noncomputable section
namespace Squares.One.Lattice
open Polynomial Filter Set

variable {J K : Type} {D E : Set (J → ℤ)} {f : (J → ℤ) → ℤ}

theorem Descent.mono (h : Descent D f) (s : D ⊆ E) : Descent E f := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,fun n hn => s (hv n hn),he⟩

theorem Flat.mono (h : Flat D f) (s : D ⊆ E) : Flat E f := by
  obtain ⟨v,c,hi,hv⟩ := h
  exact ⟨v,c,hi,fun n hn => ⟨s (hv n hn).1,(hv n hn).2⟩⟩

theorem Resolved.empty (f : (J → ℤ) → ℤ) : Resolved ∅ f :=
  ⟨fun _ => ⟨0,fun _ hb => False.elim hb⟩,fun _ _ m => by simp⟩

theorem Resolved.union (h : Resolved D f) (k : Resolved E f) : Resolved (D ∪ E) f := by
  constructor
  · intro he
    obtain ⟨m,hm⟩ := h.lower (fun e => he (e.mono subset_union_left))
    obtain ⟨n,hn⟩ := k.lower (fun e => he (e.mono subset_union_right))
    refine ⟨min m n,fun v hv => ?_⟩
    rcases hv with hv|hv
    · exact (min_le_left _ _).trans (hm v hv)
    exact (min_le_right _ _).trans (hn v hv)
  intro he hf m
  have hr := h.finite (fun e => he (e.mono subset_union_left))
    (fun e => hf (e.mono subset_union_left)) m
  have hs := k.finite (fun e => he (e.mono subset_union_right))
    (fun e => hf (e.mono subset_union_right)) m
  exact (hr.union hs).subset (fun _ hv => hv.1.imp (fun hb => ⟨hb,hv.2⟩)
    (fun hb => ⟨hb,hv.2⟩))

theorem Resolved.biUnion {A : Type} {s : Set A} (hs : s.Finite)
    (U : A → Set (J → ℤ)) (h : ∀ a ∈ s, Resolved (U a) f) :
    Resolved (⋃ a ∈ s, U a) f := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [biUnion_empty]; exact empty f
  | @insert a s _ _ ih =>
    rw [biUnion_insert]
    exact (h a (mem_insert _ _)).union (ih (fun b hb => h b (mem_insert_of_mem _ hb)))

def MapsPaths (g : (J → ℤ) → K → ℤ) : Prop :=
  ∀ v : J → ℤ[X], ∃ w : K → ℤ[X], ∀ n : ℤ, evalVec n w = g (evalVec n v)

def Faithful (D : Set (J → ℤ)) (g : (J → ℤ) → K → ℤ) : Prop :=
  ∀ v : J → ℤ[X], (∀ n ≥ 0, evalVec n v ∈ D) →
    ∀ x y : ℤ, g (evalVec x v) = g (evalVec y v) → evalVec x v = evalVec y v

theorem Resolved.transport {g : (J → ℤ) → K → ℤ} {F : (K → ℤ) → ℤ} (h : Resolved D f)
    (inj : Faithful D g) (maps : MapsPaths g) (eq : ∀ x, f x = F (g x)) :
    Resolved (g '' D) F := by
  have esc (he : ¬ Descent (g '' D) F) : ¬ Descent D f := by
    rintro ⟨v,hv,hd⟩
    obtain ⟨w,hw⟩ := maps v
    apply he
    refine ⟨w,fun n hn => ⟨_,hv n hn,(hw n).symm⟩,fun m => ?_⟩
    filter_upwards [hd m] with n h
    rwa [hw,← eq]
  constructor
  · intro he
    obtain ⟨m,hm⟩ := h.lower (esc he)
    refine ⟨m,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    rw [← eq]
    exact hm v hv
  intro he hf m
  have flat : ¬ Flat D f := by
    rintro ⟨v,c,hi,hv⟩
    obtain ⟨w,hw⟩ := maps v
    apply hf
    refine ⟨w,c,?_,fun n hn => ⟨⟨_,(hv n hn).1,(hw n).symm⟩,?_⟩⟩
    · intro a b hab
      exact hi (inj v (fun n hn => (hv n hn).1) a b
        ((hw a).symm.trans (hab.trans (hw b))))
    rw [hw,← eq]
    exact (hv n hn).2
  apply ((h.finite (esc he) flat m).image g).subset
  rintro _ ⟨⟨v,hv,rfl⟩,hm⟩
  exact ⟨v,⟨hv,by rw [eq]; exact hm⟩,rfl⟩

theorem Resolved.image {g : (J → ℤ) → K → ℤ} {F : (K → ℤ) → ℤ} (h : Resolved D f)
    (inj : Function.Injective g) (maps : MapsPaths g) (eq : ∀ x, f x = F (g x)) :
    Resolved (g '' D) F :=
  h.transport (fun _ _ _ _ h => inj h) maps eq

end Squares.One.Lattice
