import CubicMachine

/-! Finite proof sets ordered by the numerical codes of their records. Each node can use only strictly smaller records. Correct proof sets are closed under finite unions. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



abbrev Book := Finset ℕ
abbrev Rule := Book → ℕ → Prop

def prior (P : Book) (r : ℕ) := P.filter (· < r)
def Verified (T : Rule) (P : Book) := ∀ r ∈ P, T (prior P r) r
def Grows (T : Rule) := ∀ ⦃P Q : Book⦄, P ⊆ Q → ∀ r, T P r → T Q r
def BuildsProof (T : Rule) (F : Book → Prop) := ∃ P, Verified T P ∧ ∀ Q, P ⊆ Q → F Q

variable {T : Rule} {F H : Book → Prop} {P Q : Book}

theorem prior_mono (h : P ⊆ Q) (r) : prior P r ⊆ prior Q r :=
  Finset.filter_subset_filter _ h

theorem Verified.union (h : Grows T) (p : Verified T P) (q : Verified T Q) :
    Verified T (P ∪ Q) := by
  intro r hr
  rcases Finset.mem_union.mp hr with hp|hq
  · exact h (prior_mono Finset.subset_union_left r) r (p r hp)
  · exact h (prior_mono Finset.subset_union_right r) r (q r hq)

theorem Verified.insert (h : Grows T) (p : Verified T P) {r : ℕ} (hr : ∀ i ∈ P, i < r)
    (ht : T P r) : Verified T (insert r P) := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi'
  · refine h ?_ _ ht
    exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hj,hr j hj⟩
  exact h (prior_mono (Finset.subset_insert ..) _) _ (p _ hi')

namespace BuildsProof

theorem weaken (h : BuildsProof T F) (he : ∀ Q, F Q → H Q) : BuildsProof T H := by
  obtain ⟨P,hP,hf⟩ := h
  exact ⟨P,hP,fun Q hq => he Q (hf Q hq)⟩

theorem both (h : BuildsProof T F) (ht : Grows T) (k : BuildsProof T H) :
    BuildsProof T (fun P => F P ∧ H P) := by
  obtain ⟨P,hP,hf⟩ := h
  obtain ⟨Q,hQ,hg⟩ := k
  exact ⟨_,hP.union ht hQ,fun U hu => ⟨hf U (Finset.subset_union_left.trans hu),
    hg U (Finset.subset_union_right.trans hu)⟩⟩

theorem pure (h : ∀ P, F P) : BuildsProof T F := ⟨∅,by simp [Verified],fun P _ => h P⟩

theorem many {ι : Type} {G : Book → ι → Prop} (ht : Grows T)
    (s : Finset ι) (h : ∀ i ∈ s, BuildsProof T (fun P => G P i)) :
    BuildsProof T (fun P => ∀ i ∈ s, G P i) := by
  induction s using Finset.induction_on with
  | empty => exact pure (by simp)
  | @insert i s hi ih =>
    have hu := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ((h i (Finset.mem_insert_self ..)).both ht hu).weaken fun _ hp j hj => by
      rcases Finset.mem_insert.mp hj with rfl|hj'
      · exact hp.1
      exact hp.2 j hj'

theorem every {ι : Type} [Fintype ι] {G : Book → ι → Prop} (ht : Grows T)
    (h : ∀ i, BuildsProof T (fun P => G P i)) :
    BuildsProof T (fun P => ∀ i, G P i) :=
  (many (G := G) ht Finset.univ (fun i _ => h i)).weaken fun _ hp i => hp i (Finset.mem_univ _)

theorem guard {B : Prop} (h : B → BuildsProof T F) : BuildsProof T (fun P => B → F P) := by
  by_cases hb : B
  · exact (h hb).weaken fun _ hf _ => hf
  exact pure fun _ b => (hb b).elim

end BuildsProof

#print axioms Verified.insert
#print axioms BuildsProof.both
#print axioms BuildsProof.every
end CubicMin.Machine.Powers
