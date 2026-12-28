import Squares.Graph

/-!
Localization on a band of first heights. The comparison need preserve only
the abscissa and a specified sublevel. Its finite exceptional set may depend
on the threshold. Every exceptional abscissa gets its full vertical half-line.
-/
noncomputable section
namespace Squares.One.Sheet
open Polynomial Filter Set
variable {I : Type} [Fintype I] (F : Sheet I) (s : ℤ[X])

def Occurs (R : Region) (m x : ℤ) :=
  ∃ t, (x,t) ∈ R ∧ ∃ v, F.val (x,t) v ≤ m

def Localizes (P : ℤ) :=
  ∀ m, ∀ᶠ x in cofinite, F.Occurs (epi s) m x → F.Occurs (band s P) m x

theorem mem_band {P x t : ℤ} :
    (x,t) ∈ band s P ↔ eval x s ≤ t ∧ t < eval x s + P := by
  simp only [band,mem_iUnion₂,mem_Ico,graph,mem_ofPred_eq,eval_add,eval_C]
  constructor
  · rintro ⟨k,⟨h₁,h₂⟩,h₃⟩
    omega
  · intro h
    exact ⟨t - eval x s,by omega,by omega⟩

theorem band_sub (P : ℤ) : band s P ⊆ epi s := by
  rintro ⟨x,t⟩ h
  exact ((mem_band s).mp h).1

variable {F s} {P : ℤ}

theorem Coercive.finite_abscissas {R : Region} (h : F.Coercive R) (m : ℤ) :
    {x | F.Occurs R m x}.Finite := by
  apply ((h m).image (fun z => z.1.1)).subset
  rintro x ⟨t,ht,v,hv⟩
  exact ⟨((x,t),v),⟨ht,hv⟩,rfl⟩

theorem Localizes.project (h : F.Localizes s P) (m : ℤ)
    (fin : {x | F.Occurs (band s P) m x}.Finite) :
    {x | F.Occurs (epi s) m x}.Finite := by
  apply (fin.union (eventually_cofinite.mp (h m))).subset
  intro x hx
  by_cases hit : F.Occurs (band s P) m x
  · exact Or.inl hit
  exact Or.inr (fun g => hit (g hx))

theorem regular_columns (F : Sheet I) (s : ℤ[X]) {S : Set ℤ} (h : S.Finite) :
    F.Regular (⋃ x ∈ S, column s x) :=
  Regular.biUnion h _ (fun x _ => F.regular_column s x)

theorem columns_sub (s : ℤ[X]) (S : Set ℤ) : (⋃ x ∈ S, column s x) ⊆ epi s := by
  intro b h
  obtain ⟨_,_,h⟩ := mem_iUnion₂.mp h
  exact h.1

theorem Localizes.lower (h : F.Localizes s P) (he : ¬ F.Escapes (epi s)) :
    F.Bounded (epi s) := by
  obtain ⟨m,hm⟩ := (F.regular_band s P).lower (fun e => he (e.mono (band_sub _ _)))
  have small : {x | F.Occurs (band s P) (m-1) x}.Finite := by
    apply (finite_empty : (∅ : Set ℤ).Finite).subset
    rintro x ⟨t,ht,v,hv⟩
    have := hm _ ht v
    omega
  have fin := h.project (m-1) small
  obtain ⟨k,hk⟩ := (F.regular_columns s fin).lower (fun e => he (e.mono (columns_sub _ _)))
  refine ⟨min m k,?_⟩
  rintro ⟨x,t⟩ hb v
  by_cases hv : F.val (x,t) v ≤ m-1
  · have hx : F.Occurs (epi s) (m-1) x := ⟨t,hb,v,hv⟩
    exact (min_le_right _ _).trans (hk _ (mem_biUnion hx ⟨hb,rfl⟩) v)
  omega

theorem Localizes.finite (h : F.Localizes s P) (he : ¬ F.Escapes (epi s))
    (hf : ¬ F.Flat (epi s)) : F.Coercive (epi s) := by
  have good := (F.regular_band s P).finite (fun e => he (e.mono (band_sub _ _)))
    (fun f => hf (f.mono (band_sub _ _)))
  intro m
  have fin := h.project m (good.finite_abscissas m)
  have all := (F.regular_columns s fin).finite (fun e => he (e.mono (columns_sub _ _)))
    (fun f => hf (f.mono (columns_sub _ _)))
  apply (all m).subset
  rintro ⟨⟨x,t⟩,v⟩ ⟨hb,hv⟩
  have hx : F.Occurs (epi s) m x := ⟨t,hb,v,hv⟩
  exact ⟨mem_biUnion hx ⟨hb,rfl⟩,hv⟩

/-- The band width need only be specified for instances without descent. -/
theorem regular_epi (h : ¬ F.Escapes (epi s) → ∃ P, F.Localizes s P) :
    F.Regular (epi s) := by
  constructor
  · intro he
    obtain ⟨_,hP⟩ := h he
    exact hP.lower he
  intro he hf
  obtain ⟨_,hP⟩ := h he
  exact hP.finite he hf

end Squares.One.Sheet
