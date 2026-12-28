import Squares.Results
import Squares.Proper

/-! Positivity with an optional coercivity requirement on an integer sheet. -/

namespace Squares.One.Search
open Polynomial Set Curve Sheet

variable {I : Type} [Fintype I] {strict : Bool} {F : Sheet I} {R S : Region}

def Clean (strict : Bool) (F : Sheet I) (R : Region) :=
  (∀ b ∈ R, ∀ v, 0 ≤ F.val b v) ∧ (strict = true → F.Coercive R)

theorem Clean.subset (h : Clean strict F S) (e : R ⊆ S) : Clean strict F R :=
  ⟨fun b hb => h.1 b (e hb),fun k m => (h.2 k m).subset fun _ a => ⟨e a.1,a.2⟩⟩

theorem clean_union : Clean strict F (R ∪ S) ↔ Clean strict F R ∧ Clean strict F S := by
  refine ⟨fun h => ⟨h.subset subset_union_left,h.subset subset_union_right⟩,?_⟩
  rintro ⟨a,b⟩
  refine ⟨fun z hz => hz.elim (a.1 z) (b.1 z),fun k m => ?_⟩
  exact ((a.2 k m).union (b.2 k m)).subset fun _ h =>
    h.1.elim (fun h' => .inl ⟨h',h.2⟩) (fun h' => .inr ⟨h',h.2⟩)

theorem clean_biUnion {A : Type} {s : Set A} (hs : s.Finite) (R : A → Region) :
    Clean strict F (⋃ a ∈ s, R a) ↔ ∀ a : s, Clean strict F (R a) := by
  constructor
  · exact fun h a => h.subset (subset_iUnion₂_of_subset a a.property Subset.rfl)
  intro h
  constructor
  · intro b hb
    obtain ⟨a,ha,hb⟩ := mem_iUnion₂.mp hb
    exact (h ⟨a,ha⟩).1 b hb
  intro k m
  apply (hs.biUnion (t := fun a => F.low (R a) m) (fun a ha => (h ⟨a,ha⟩).2 k m)).subset
  intro z hz
  obtain ⟨a,ha,hb⟩ := mem_iUnion₂.mp hz.1
  exact mem_iUnion₂.mpr ⟨a,ha,hb,hz.2⟩

theorem clean_chart {x t : Curve} (hi : Function.Injective fun n => (x n,t n))
    (Q : Family I) (eq : ∀ n v, Q.val n v = F.val (x n,t n) v) :
    Q.Good ∧ (strict = true → Q.Proper) ↔ Clean strict F (chart x.poly t.poly) := by
  constructor
  · rintro ⟨g,c⟩
    constructor
    · rintro _ ⟨n,hn,rfl⟩ v
      simp only [eval_poly,← eq]
      exact g n hn v
    intro k m
    apply ((c k m).image (fun z => ((x z.1,t z.1),z.2))).subset
    rintro ⟨b,v⟩ ⟨⟨n,hn,e⟩,h⟩
    change (eval n x.poly,eval n t.poly) = b at e
    rw [eval_poly,eval_poly] at e
    subst b
    exact ⟨(n,v),⟨hn,by rw [eq]; exact h⟩,rfl⟩
  rintro ⟨g,c⟩
  have mem (n) (hn : 0 ≤ n) : (x n,t n) ∈ chart x.poly t.poly :=
    ⟨n,hn,by simp⟩
  refine ⟨fun n hn v => by rw [eq]; exact g _ (mem n hn) v,fun k m => ?_⟩
  apply Set.Finite.of_injOn (f := fun z : ℤ × (I → ℤ) => ((x z.1,t z.1),z.2))
    _ _ (c k m)
  · exact fun z h => ⟨mem z.1 h.1,by rw [← eq]; exact h.2⟩
  intro a _ b _ e
  have e₂ := congrArg Prod.snd e
  exact Prod.ext (hi (congrArg Prod.fst e)) e₂

namespace Cost
open Cubic
variable (G : Input I) (h : Core G.base) (strict : Bool)

include h in
theorem clean_nice (R : Region) :
    Clean strict (sheet h) R ↔ Nice strict (domain I R) G.run := by
  have e (z : Var I → ℤ) :
      (sheet h).val (unpack z).1 (unpack z).2 = 2*G z := by
    change 2*G (pack (unpack z)) = _
    rw [pack_unpack]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro z hz
      have t := a (unpack z).1 hz (unpack z).2
      rw [e] at t
      omega
    intro k m
    apply ((b k (2*m)).image pack).subset
    intro z hz
    refine ⟨unpack z,⟨hz.1,?_⟩,pack_unpack z⟩
    rw [e]
    exact Int.mul_le_mul_of_nonneg_left hz.2 (by decide)
  rintro ⟨a,b⟩
  constructor
  · intro z hz v
    exact mul_nonneg (by decide : (0:ℤ) ≤ 2) (a (pack (z,v)) hz)
  intro k m
  apply ((b k (m/2)).image unpack).subset
  intro z hz
  have t := hz.2
  change 2*G (pack z) ≤ m at t
  exact ⟨pack z,⟨hz.1,by omega⟩,unpack_pack z⟩

end Cost
end Squares.One.Search
