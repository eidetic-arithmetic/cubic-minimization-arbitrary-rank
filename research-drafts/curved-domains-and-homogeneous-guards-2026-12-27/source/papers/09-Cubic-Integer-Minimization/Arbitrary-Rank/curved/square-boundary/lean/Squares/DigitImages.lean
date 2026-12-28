import Squares.DigitGrowth
import Squares.DigitFinite
import Squares.Images

/-! Exact images, all fibre quantifiers and the two optimization tests. -/
noncomputable section
namespace Squares.Digits.System
variable {d D : ℕ} (P : System d D)

def fibre (n : ℤ) (bd : Bool) (y : ℤ) :=
  {z : P.Pt ℤ | On bd z ∧ cubic n z = y}

def Unbounded (n : ℤ) (bd : Bool) :=
  ∀ h : ℤ, ∃ z : P.Pt ℤ, On bd z ∧ cubic n z < h

def Coercive (n : ℤ) (bd : Bool) :=
  ∀ h : ℤ, (P.sublevel n bd h).Finite

variable {P} {n : ℤ}

theorem lift_above (yes : P.Accepts n) (bd : Bool) (y l : ℤ) :
    ∃ z ∈ P.fibre n bd y, l < base z.f := by
  obtain ⟨v,hv⟩ := yes
  obtain ⟨L,hL⟩ := P.score_below v y
  let b := max L (l+1)
  have high : L ≤ b := le_max_left _ _
  have large : l+1 ≤ b := le_max_right _ _
  obtain ⟨r,hr⟩ := pad_exists (show 0 ≤ y - P.score b v by have := hL b high; omega)
  refine ⟨P.build b v r, ⟨P.on_build b r bd v, ?_⟩, ?_⟩
  · rw [P.build_value b v r n (.inr hv), hr]
    ring
  · rw [P.build_base]
    omega

theorem member_infinite (yes : P.Accepts n) (bd : Bool) (y : ℤ) :
    (P.fibre n bd y).Infinite := by
  intro h
  obtain ⟨l,hl⟩ := (h.image (fun z => base z.f)).bddAbove
  obtain ⟨z,hz,hb⟩ := lift_above yes bd y l
  exact hb.not_ge (hl ⟨z,hz,rfl⟩)

theorem nonmember_unique (no : ¬ P.Accepts n) (bd : Bool) :
    P.fibre n bd 0 = {P.build 0 0 0} := by
  have h0 := P.on_build (0 : ℤ) 0 bd 0
  have score : cubic n (P.build 0 0 0) = 0 := by rw [P.at_origin]; simp [padCost]
  ext z
  exact ⟨fun h => unique_zero no h.1 h0 h.2 score,
    fun h => by rw [Set.mem_singleton_iff] at h; subst z; exact ⟨h0,score⟩⟩

variable (P n)

theorem exact_image (bd : Bool) (y : ℤ) :
    (P.fibre n bd y).Nonempty ↔ 0 ≤ y ∨ P.Accepts n := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact or_iff_not_imp_right.mpr (fun no => (abs_nonneg z.M).trans (cutoff no hz))
  · rintro (hy|yes)
    · obtain ⟨r,hr⟩ := pad_exists hy
      exact ⟨P.build 0 0 r, P.on_build 0 r bd 0, (P.at_origin n r).trans hr⟩
    · obtain ⟨z,hz,_⟩ := lift_above yes bd y 0
      exact ⟨z,hz⟩

theorem unbounded_iff (bd : Bool) : P.Unbounded n bd ↔ P.Accepts n := by
  constructor
  · intro h
    obtain ⟨z,hz,neg⟩ := h 0
    by_contra no
    exact neg.not_ge ((abs_nonneg z.M).trans (cutoff no hz))
  · intro yes H
    obtain ⟨z,hz,hf⟩ := (P.exact_image n bd (H-1)).2 (Or.inr yes)
    exact ⟨z,hz,by omega⟩

theorem fibre_finite_iff (bd : Bool) (y : ℤ) :
    (P.fibre n bd y).Finite ↔ ¬ P.Accepts n := by
  refine ⟨fun h yes => member_infinite yes bd y h, fun no => ?_⟩
  exact (nonmember_finite no bd y).subset fun _ hz => ⟨hz.1,hz.2.le⟩

theorem coercive_iff (bd : Bool) : P.Coercive n bd ↔ ¬ P.Accepts n :=
  ⟨fun h yes => member_infinite yes bd 0 ((h 0).subset (fun _ hz => ⟨hz.1,hz.2.le⟩)),
    fun no => nonmember_finite no bd⟩

end Squares.Digits.System
