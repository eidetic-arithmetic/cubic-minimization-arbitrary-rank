import Squares.WeightedLift

/-! Exact image, uniqueness at the bottom, and individual fibre statements
on the hard domain. The auxiliary variables have no side conditions. -/
noncomputable section
namespace Squares.One.Readings
open Joint Set
variable {I : Type} [Fintype I] {D : Set (I → ℤ)} (S : Readings D) {d e : ℕ}
    {C : Circuit d e} {n : ℤ}

def fibre (C : Circuit d e) (n y : ℤ) :=
  {z ∈ domain D d | S.value C n z = y}

theorem infinite (hC : C.ZeroStart) (hn : C.Accepts n) (y : ℤ) :
    (S.fibre C n y).Infinite := by
  intro hf
  obtain ⟨l,hl⟩ := (hf.image Joint.price).bddAbove
  obtain ⟨a,ha,h0⟩ := hC n hn
  let x := max (Squares.cost e 6 a - y) (l+1)
  have h₁ : Squares.cost e 6 a - y ≤ x := le_max_left _ _
  have h₂ : l+1 ≤ x := le_max_right _ _
  obtain ⟨r,hr⟩ := pad_exists (show 0 ≤ y-Squares.cost e 6 a+x by omega)
  have hz : S.solution x a r ∈ S.fibre C n y := by
    refine ⟨S.feasible _ _ _,?_⟩
    rw [S.solution_value C n ha h0,hr]
    ring
  have le : x ≤ l := hl ⟨_,hz,rfl⟩
  omega

theorem image (hd : 2 ≤ d) (hC : C.ZeroStart) (n y : ℤ) :
    (S.fibre C n y).Nonempty ↔ 0 ≤ y ∨ C.Accepts n := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact or_iff_not_imp_right.mpr (fun hn => (S.bounds hd hn hz).2.1)
  rintro (hy|hn)
  · obtain ⟨r,hr⟩ := pad_exists hy
    exact ⟨_,S.feasible _ _ _,(S.lifted_start C n r).trans hr⟩
  exact (S.infinite hC hn y).nonempty

theorem unique (hd : 2 ≤ d) (hn : ¬ C.Accepts n) :
    ∃! z, z ∈ S.fibre C n 0 := by
  let r : Fin 4 → ℤ := 0
  let z := S.writeAt 0 0 (start d r)
  have hz : z ∈ S.fibre C n 0 := by
    refine ⟨S.feasible _ _ _,?_⟩
    rw [show z = _ from rfl,S.lifted_start]
    simp [r,padCost]
  refine ⟨z,hz,fun w hw => S.record_injective ?_⟩
  exact (S.zero_record hd hn hw.1 hw.2).trans (S.zero_record hd hn hz.1 hz.2).symm

theorem sublevels (hd : 2 ≤ d) (hC : C.ZeroStart) (n : ℤ) :
    (∀ H, (S.sublevel C n H).Finite) ↔ ¬ C.Accepts n := by
  refine ⟨fun hv hn => S.infinite hC hn 0 ((hv 0).subset ?_),fun hn H => S.finite hd hn H⟩
  exact fun z hz => ⟨hz.1,hz.2.le⟩

theorem fibres (hd : 2 ≤ d) (hC : C.ZeroStart) (n y : ℤ) :
    (S.fibre C n y).Finite ↔ ¬ C.Accepts n := by
  refine ⟨fun h hn => S.infinite hC hn y h,fun hn => (S.finite hd hn y).subset ?_⟩
  exact fun z hz => ⟨hz.1,hz.2.le⟩

theorem unbounded (hd : 2 ≤ d) (hC : C.ZeroStart) (n : ℤ) :
    (∀ h : ℤ, ∃ z ∈ domain D d, S.value C n z < h) ↔ C.Accepts n := by
  constructor
  · intro h
    obtain ⟨z,hz,hf⟩ := h 0
    by_contra hn
    exact hf.not_ge (S.bounds hd hn hz).2.1
  intro hn h
  obtain ⟨z,hz,he⟩ := (S.image hd hC n (h-1)).mpr (.inr hn)
  exact ⟨z,hz,by omega⟩

end Squares.One.Readings
