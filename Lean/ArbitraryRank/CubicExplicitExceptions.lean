import CubicExplicitTrialProgram

/-! Finite lists of distinct nonzero normals covering a box in the dual integer lattice. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine


def Rows (k : ℕ) (l : List ℕ) := (Frames.exceptions k l).map Pivot.entries

def Covers (k N : ℕ) (l : List ℕ) :=
  (Rows k l).Nodup ∧ 0 ∉ Rows k l ∧
  ∀ a : Space (Index k), ZedV a → Box N a → a ≠ 0 → a ∈ Rows k l

theorem rows_ofFn (k : ℕ) (l : List ℕ) : Rows k l =
    List.ofFn (fun i => Pivot.entries (Frames.normal k (l.get i))) := by
  change Rows k l = List.ofFn (Pivot.entries ∘ (Frames.normal k ∘ l.get))
  rw [← List.map_ofFn,← List.map_ofFn,List.ofFn_get]
  rfl

variable {k N : ℕ} {l : List ℕ}

def rowCode (a : Index k → RCF.Small N) :=
  arrayCode fun i => signedCode (a (finSuccEquiv k i)).val

theorem read_row (a : Index k → RCF.Small N) :
    Pivot.entries (Frames.normal k (rowCode a)) = RCF.point a := by
  funext i
  simp [Pivot.entries,Frames.normal,RCF.Level.coeff,col,rowCode,RCF.point,zvec]

theorem cover_exists (k N : ℕ) : ∃ z, Covers k N (fieldList z) := by
  let s := Finset.univ.filter fun a : Index k → RCF.Small N => RCF.point a ≠ 0
  have hi : Function.Injective (@RCF.point (Index k) N) := by
    intro a b h
    exact funext fun i => Subtype.ext (Int.cast_injective (α := ℝ*) (congrFun h i))
  refine ⟨Encodable.encode (s.toList.map rowCode),?_⟩
  have hh : Rows k (s.toList.map rowCode) = s.toList.map RCF.point := by
    simp [Rows,Frames.exceptions,List.map_map,Function.comp_def,read_row]
  rw [fieldList_encode,Covers,hh]
  refine ⟨s.nodup_toList.map hi,?_,?_⟩
  · rintro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2 he
  intro a ha hb hn
  obtain ⟨d,rfl⟩ := RCF.point_of ha hb
  exact List.mem_map.mpr ⟨d,Finset.mem_toList.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hn⟩),rfl⟩

theorem Covers.distinct (h : Covers k N l) : (Frames.exceptions k l).Nodup :=
  List.Nodup.of_map _ h.1

theorem Covers.proper (h : Covers k N l) : ∀ a ∈ Frames.exceptions k l, a ≠ 0 := by
  rintro _ ha rfl
  exact h.2.1 (List.mem_map.mpr ⟨_,ha,rfl⟩)

theorem Covers.free (h : Covers k N l) {x : Space (Index k)}
    (hx : ∀ a ∈ Frames.exceptions k l, a x ≠ 0) : FreeOf N x := by
  intro a ha hb he
  by_contra hn
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (h.2.2 _ ha hb hn)
  exact hx w hw ((entries_eq w x).symm.trans he)

#print axioms cover_exists
#print axioms Covers.free
end CubicMin.Explicit
