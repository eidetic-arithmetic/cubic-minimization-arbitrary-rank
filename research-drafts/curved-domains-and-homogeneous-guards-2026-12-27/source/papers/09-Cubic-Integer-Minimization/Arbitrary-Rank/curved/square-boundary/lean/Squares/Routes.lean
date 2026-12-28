import Squares.Results
import Squares.Affine

/-!
Executable affine substitutions and finite covers. A chart need only
be injective on its domain. Different charts may overlap.
-/

namespace Squares.One.Search
open Set Squares.One.Lattice

variable {J K : Type}

structure Route (J K : Type) where
  run : (J → ℤ) → K → ℤ
  affine : ∃ A : K → MvPolynomial J ℤ, (∀ i, (A i).totalDegree ≤ 1) ∧ run = point A

instance : CoeFun (Route J K) (fun _ => (J → ℤ) → K → ℤ) := ⟨Route.run⟩

def Cost.after (F : Cost K) (g : Route J K) : Cost J where
  run z := F (g z)
  valid := by
    obtain ⟨A,ha,ea⟩ := g.affine
    obtain ⟨p,hp,ep⟩ := F.valid
    refine ⟨substitution A p,(substitution_degree _ ha _).trans hp,fun z => ?_⟩
    rw [ep,ea,substitute_eval]

variable {D : Set (J → ℤ)} {strict : Bool}

theorem nice_image (F : Cost K) (g : Route J K) (inj : D.InjOn g.run) :
    Nice strict D (F.after g).run ↔ Nice strict (g '' D) F.run := by
  constructor
  · rintro ⟨h,c⟩
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      exact h x hx
    intro k m
    apply ((c k m).image g.run).subset
    rintro _ ⟨⟨x,hx,rfl⟩,hv⟩
    exact ⟨x,⟨hx,hv⟩,rfl⟩
  rintro ⟨h,c⟩
  refine ⟨fun z hz => h _ ⟨z,hz,rfl⟩,fun k m => ?_⟩
  exact Set.Finite.of_injOn (f := g.run) (t := {w ∈ g '' D | F w ≤ m})
    (fun z a => ⟨⟨z,a.1,rfl⟩,a.2⟩) (inj.mono fun _ a => a.1) (c k m)

theorem nice_union {A : Type} {S : Set A} (hs : S.Finite) (D : A → Set (J → ℤ))
    (f : (J → ℤ) → ℤ) :
    Nice strict (⋃ a ∈ S, D a) f ↔ ∀ a : S, Nice strict (D a) f := by
  constructor
  · intro t a
    have sub : D a ⊆ ⋃ b ∈ S, D b := subset_iUnion₂_of_subset a a.property Subset.rfl
    exact ⟨fun z hz => t.1 _ (sub hz),fun k m =>
      (t.2 k m).subset fun _ b => ⟨sub b.1,b.2⟩⟩
  intro t
  constructor
  · intro z hz
    obtain ⟨a,ha,hz⟩ := mem_iUnion₂.mp hz
    exact (t ⟨a,ha⟩).1 z hz
  intro k m
  apply (hs.biUnion (t := fun a => {z ∈ D a | f z ≤ m})
    (fun a ha => (t ⟨a,ha⟩).2 k m)).subset
  intro z hz
  obtain ⟨a,ha,hz'⟩ := mem_iUnion₂.mp hz.1
  exact mem_iUnion₂.mpr ⟨a,ha,hz',hz.2⟩

def nice_empty (strict : Bool) (f : (J → ℤ) → ℤ) : Seek (Nice strict ∅ f) :=
  (Seek.check True).iff (by simp [Nice,Coercive])

variable {F : Cost J}

def Method.nice (A : Method D F) (strict : Bool) : Seek (Nice strict D F.run) :=
  (A.trial strict 0).iff (nice_sub _ _ _ _)

inductive Outcome (D : Set (J → ℤ)) (F : Cost J) : Type where
  | empty (proof : D = ∅)
  | answer (value : Answer D F)

def Method.optimize [Fintype J] [DecidableEq J] [Encodable J] (A : Method D F)
    (ok : Decidable D.Nonempty) : Outcome D F :=
  let _ := ok
  if h : D.Nonempty then .answer (A.result h)
  else .empty (Set.not_nonempty_iff_eq_empty.mp h)

end Squares.One.Search
