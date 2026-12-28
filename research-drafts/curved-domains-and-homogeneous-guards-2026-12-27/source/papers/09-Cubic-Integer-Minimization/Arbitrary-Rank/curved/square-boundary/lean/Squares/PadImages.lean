import Squares.PadScale

/-! The image dichotomy at each positive integral scale. -/
namespace Squares.Pads
variable {d e : ℕ} {B : Circuit d e} {s K n y : ℤ}

theorem finite (hd : 2 ≤ d) (hK : 6 ≤ K) (hs : 0 < s) (hn : ¬ B.Accepts n)
    (bd : Bool) (h : ℤ) : (level B s K n bd (Set.Iic h)).Finite := by
  apply (nonmember_finite hd hK hn bd h).subset
  intro z hz
  exact ⟨hz.1,(compare hd hK hs hn hz.1).trans hz.2⟩

theorem unique (hd : 2 ≤ d) (hK : 6 ≤ K) (hs : 0 < s) (hn : ¬ B.Accepts n)
    (bd : Bool) : level B s K n bd {0} = {start d (fun _ => 0)} := by
  ext z
  constructor
  · rintro ⟨hz,hf⟩
    exact origin_rigidity hd hK hn hz ((compare hd hK hs hn hz).trans_eq hf)
  intro h
  rw [Set.mem_singleton_iff] at h
  subst z
  refine ⟨start_on _ _ _,?_⟩
  have he : trim (start d (fun _ => (0:ℤ))) = start d (fun _ => (0:ℤ)) := rfl
  apply Set.mem_singleton_iff.mpr
  rw [scaled,he,start_value]
  simp [start,padCost]

theorem infinite (hs : 0 < s) (hn : B.Accepts n) (K y : ℤ) (bd : Bool) :
    (level B s K n bd {y}).Infinite := by
  intro hf
  obtain ⟨l,hl⟩ := (hf.image Point.x).bddAbove
  obtain ⟨a,ha,hg⟩ := hn
  let x := max (cost e K a + |y|) (l+1)
  have h₁ : cost e K a + |y| ≤ x := le_max_left _ _
  have h₂ : l+1 ≤ x := le_max_right _ _
  have h₄ : s*(cost e K a-x) ≤ y := by
    have := mul_nonneg (by omega : 0 ≤ s-1) (show 0 ≤ x - cost e K a by have := abs_nonneg y; omega)
    linarith [neg_le_abs y]
  obtain ⟨r,hr⟩ := pad_exists (sub_nonneg.mpr h₄)
  have hz : {exactPoint x a with pad := r} ∈ level B s K n bd {y} := by
    refine ⟨exactPoint_on bd x a,Set.mem_singleton_iff.mpr ?_⟩
    rw [solution B s K n x ha hg,hr]
    ring
  exact (show ¬ x ≤ l by omega) (hl ⟨_,hz,rfl⟩)

theorem image (hd : 2 ≤ d) (hK : 6 ≤ K) (hs : 0 < s) (n y : ℤ) (bd : Bool) :
    (level B s K n bd {y}).Nonempty ↔ 0 ≤ y ∨ B.Accepts n := by
  constructor
  · rintro ⟨z,hz,hf⟩
    apply or_iff_not_imp_right.mpr
    exact fun hn => (nonmember_nonnegative hd hK hn hz).trans
      ((compare hd hK hs hn hz).trans_eq hf)
  rintro (hy|hn)
  · obtain ⟨r,hr⟩ := pad_exists hy
    refine ⟨start d r,start_on _ _ _,Set.mem_singleton_iff.mpr ?_⟩
    change s * B.cubic K n (start d (fun _ => 0)) + padCost r = y
    rw [start_value,hr]
    simp [padCost]
  exact (infinite hs hn K y bd).nonempty

end Squares.Pads
