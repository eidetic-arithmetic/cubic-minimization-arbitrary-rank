import Squares.Sublevels
import Squares.Rigidity
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Lattice

/-! Both integer images and both fibre quantifiers for the same objective. -/

namespace Squares

variable {d e : ℕ} {C : Circuit d e} {K n y : ℤ}

def Circuit.fibre (C : Circuit d e) (K n : ℤ) (bd : Bool) (y : ℤ) :=
  {z : Point d ℤ | z.On bd ∧ C.cubic K n z = y}

def Circuit.Hits (C : Circuit d e) (K n : ℤ) (bd : Bool) (y : ℤ) :=
  (C.fibre K n bd y).Nonempty

def Circuit.Unbounded (C : Circuit d e) (K n : ℤ) (bd : Bool) :=
  ∀ h : ℤ, ∃ z, z.On bd ∧ C.cubic K n z < h

def Circuit.Coercive (C : Circuit d e) (K n : ℤ) (bd : Bool) :=
  ∀ h : ℤ, (C.sublevel K n bd h).Finite

theorem pad_exists (hy : 0 ≤ y) : ∃ p : Fin 4 → ℤ, padCost p = y := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares y.toNat
  refine ⟨![(a:ℤ), (b:ℤ), (c:ℤ), (d:ℤ)], ?_⟩
  have hn := congrArg (fun t : ℕ => (t:ℤ)) h
  push_cast at hn
  rw [Int.toNat_of_nonneg hy] at hn
  simp [padCost, Fin.sum_univ_succ]
  linarith

theorem nonnegative_hits (C : Circuit d e) (K n : ℤ) (bd : Bool) (hy : 0 ≤ y) :
    C.Hits K n bd y := by
  obtain ⟨p,hp⟩ := pad_exists hy
  exact ⟨start d p, start_on _ _ _, (start_value C K n p).trans hp⟩

theorem member_lift (hn : C.Accepts n) (K : ℤ) (bd : Bool) (y l : ℤ) :
    ∃ z ∈ C.fibre K n bd y, l < z.x := by
  obtain ⟨a,hin,hg⟩ := hn
  let x := max (cost e K a - y) (l+1)
  have h₁ : cost e K a - y ≤ x := le_max_left _ _
  have h₂ : l+1 ≤ x := le_max_right _ _
  obtain ⟨p,hp⟩ := pad_exists (show 0 ≤ y - (cost e K a - x) by omega)
  let z := exactPoint x a
  refine ⟨{z with pad := p}, ⟨exactPoint_on bd x a, ?_⟩, show l < x by omega⟩
  have h : C.cubic K n z = cost e K a - x := exact_value C K n x a hin hg
  have hpad : padCost z.pad = 0 := by simp [z, exactPoint, padCost]
  have eq : C.cubic K n {z with pad := p} = C.cubic K n z + padCost p := by
    change K^2 * C.energy n z + padCost p - z.x = _ + _
    rw [Circuit.cubic, hpad]
    ring
  rw [eq, h, hp]
  ring

theorem member_infinite (hn : C.Accepts n) (K : ℤ) (bd : Bool) (y : ℤ) :
    (C.fibre K n bd y).Infinite := by
  intro h
  obtain ⟨l,hl⟩ := (h.image Point.x).bddAbove
  obtain ⟨z,hz,hx⟩ := member_lift hn K bd y l
  exact hx.not_ge (hl ⟨z,hz,rfl⟩)

theorem nonmember_nonnegative {z : Point d ℤ} {bd : Bool} (hd : 2 ≤ d)
    (hK : 6 ≤ K) (hn : ¬ C.Accepts n) (hz : z.On bd) : 0 ≤ C.cubic K n z := by
  by_cases hx : 1 ≤ z.x
  · have := nonmember_cutoff hd hK hn hz hx
    omega
  · have := C.lower K n hz.2.1
    omega

theorem exact_image (C : Circuit d e) (hd : 2 ≤ d) (hK : 6 ≤ K) (n : ℤ)
    (bd : Bool) (y : ℤ) : C.Hits K n bd y ↔ 0 ≤ y ∨ C.Accepts n := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact or_iff_not_imp_right.mpr fun hn => nonmember_nonnegative hd hK hn hz
  · rintro (hy|hn)
    · exact nonnegative_hits C K n bd hy
    · obtain ⟨z,hz,_⟩ := member_lift hn K bd y 0
      exact ⟨z,hz⟩

theorem unbounded_iff (C : Circuit d e) (hd : 2 ≤ d) (hK : 6 ≤ K) (n : ℤ) (bd : Bool) :
    C.Unbounded K n bd ↔ C.Accepts n := by
  constructor
  · intro h
    obtain ⟨z,hz,hf⟩ := h 0
    by_contra hn
    exact hf.not_ge (nonmember_nonnegative hd hK hn hz)
  · intro hn h
    obtain ⟨z,hz,hf⟩ := (exact_image C hd hK n bd (h-1)).2 (Or.inr hn)
    exact ⟨z,hz,by omega⟩

theorem nonmember_unique (hd : 2 ≤ d) (hK : 6 ≤ K) (hn : ¬ C.Accepts n) (bd : Bool) :
    C.fibre K n bd 0 = {start d (fun _ => 0)} := by
  ext z
  constructor
  · intro h
    exact origin_rigidity hd hK hn h.1 h.2.le
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst z
    exact ⟨start_on _ _ _, by simp [start_value, padCost]⟩

theorem coercive_iff (C : Circuit d e) (hd : 2 ≤ d) (hK : 6 ≤ K) (n : ℤ) (bd : Bool) :
    C.Coercive K n bd ↔ ¬ C.Accepts n := by
  constructor
  · intro h hn
    exact member_infinite hn K bd 0 ((h 0).subset (fun z hz => ⟨hz.1,hz.2.le⟩))
  · exact fun hn => nonmember_finite hd hK hn bd

theorem fibre_finite_iff (C : Circuit d e) (hd : 2 ≤ d) (hK : 6 ≤ K) (n : ℤ)
    (bd : Bool) (y : ℤ) : (C.fibre K n bd y).Finite ↔ ¬ C.Accepts n := by
  constructor
  · intro h hn
    exact member_infinite hn K bd y h
  · intro hn
    exact (nonmember_finite hd hK hn bd y).subset fun _ hz => ⟨hz.1,hz.2.le⟩

end Squares
