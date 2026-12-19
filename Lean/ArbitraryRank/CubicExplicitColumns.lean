import CubicExplicitTrial
import CubicFrameProgram

/-! Turn a successful real test into the required horizontal integral columns by the existing lattice transference alternative. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers Filter Pivot
open Fintype (card)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {D : Dialect} {x : Space ι} {u : ℕ → Space ι}
open Pivot.ScaleRows
variable {l : τ → Form ι} {m N : ℕ}


theorem entries_zero {y : Form ι} (h : Pivot.entries y = 0) : y = 0 := by
  apply LinearMap.ext
  intro v
  rw [← entries_eq,h,zero_dotProduct,LinearMap.zero_apply]

theorem from_trial {l : τ → Form (Option ι)} (A : EffectiveSubspace.Statement)
    (hl : ∀ i, AlgL (l i)) (ht : Trial D (added l) m N) (hm : m ≠ 0)
    {v : Space ι} (hv : ZedV v) (hf : FreeOf N (aff v)) : Good l v m := by
  obtain ⟨hc,hg⟩ := ht _ hv.aff.std hf (screen_int A D N hv.aff)
  rcases scaled (fun i => (added_alg hl i).std) Sum.inr (fun _ => rfl)
      hv.aff.std hc hm with ⟨_,_,hr,hs⟩|ho
  · exact horizontal hv hr hs
  obtain ⟨y,a,hy,hn,ha,hb,rfl⟩ := ho
  exact (hn (entries_zero (hg a ha hb (screen_int A D N hy)))).elim

def front (D : Dialect) (k r : ℕ) (i : Fin (r+1)) := Frames.row D k i.val

def FrameTrial (D : Dialect) (k r N : ℕ) :=
  k = 0 ∨ Trial D (added (front D k r)) ((r+1)*2) N

theorem frame_trial_exists (D : Dialect) (k r : ℕ) : ∃ N, FrameTrial D k r N := by
  by_cases e : k = 0
  · exact ⟨0,.inl e⟩
  have : Nonempty (Fin k) := ⟨⟨0,Nat.pos_of_ne_zero e⟩⟩
  have hl : ∀ i, AlgL (front D k r i) := fun i => Frames.alg _ _
  obtain ⟨N,hN⟩ := trial_exists D (added_alg hl) ((r+1)*2)
  exact ⟨N,.inr hN⟩

def frameCost (k r : ℕ) := cost (Fin k) (Fin (r+1)) ((r+1)*2)

theorem columns {k r : ℕ} (A : EffectiveSubspace.Statement) (ht : FrameTrial D k r N)
    {v : Space (Fin k)} (hv : ZedV v) (hf : FreeOf N (aff v)) :
    ∃ P : Op (Fin k), ZMap P ∧ Function.Injective P ∧
      ∀ i ≤ r, ∀ j, |Frames.row D k i (hor (P (unitV j)))|^((r+1)*2) ≤
        (frameCost k r:ℝ*) * gauge (aff v) * |Frames.row D k i (aff v)|^((r+1)*2) := by
  rcases ht with rfl|ht
  · exact ⟨LinearMap.id,ZMap.id,Function.injective_id,fun _ _ j => Fin.elim0 j⟩
  obtain ⟨P,hz,hi,h⟩ := from_trial A (fun i => Frames.alg _ _) ht (by omega) hv hf
  exact ⟨P,hz,hi,fun i h' => h ⟨i,Nat.lt_succ_of_le h'⟩⟩

#print axioms frame_trial_exists
#print axioms columns
end CubicMin.Explicit
