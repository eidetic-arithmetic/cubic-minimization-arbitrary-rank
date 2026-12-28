import Squares.PivotData

/-!
A single finite-index frame suffices for every late parameter. Each
residue may use its own positive period for the centre coordinate.
-/
noncomputable section
namespace Squares.One.Search
open Polynomial Filter
variable {I : Type} [Fintype I] [DecidableEq I]

def Inverse (n : ℤ) (v w : I → I → ℤ[X]) :=
  ∀ i j, ∑ k, w i k * v k j = if i=j then C n else 0

theorem inverse_iff (n : ℤ) (v : I → I → ℤ[X]) :
    (∃ w, Inverse n v w) ↔ Covers n v := by
  constructor
  · rintro ⟨w,hw⟩ x
    refine ⟨fun k => ∑ i, x i * w i k,?_⟩
    funext j
    simp only [combination, Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    have e (i : I) : ∑ k, x i * w i k * v k j = x i * (if i=j then C n else 0) := by
      rw [← hw,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    simp only [e]
    simp [mul_comm]
  intro h
  choose w hw using fun i => h (axes i)
  refine ⟨w,fun i j => ?_⟩
  simpa [combination,Finset.sum_apply,axes,mul_ite] using congrFun (hw i) j

variable {H : Matrix I I ℤ[X]} {b : I → ℤ[X]}

theorem covers_late [Nonempty I] (hs : ∀ i j, H i j = H j i)
    (h : ∀ᶠ x in atTop, ∃ m : ℤ, ∀ z, m ≤ cost H b 1 x z) :
    ∃ (n : ℤ) (v w : I → I → ℤ[X]), n ≠ 0 ∧ Inverse n v w ∧
      ∀ᶠ M in atTop, ∀ r : Residue I n, ∃ D : ℤ, 0 < D ∧
        ∀ a ≥ M, Rule (gram H v) (translated H b 1 (asVector r) v) a D := by
  classical
  have ok : Progressions H b 1 := by
    rcases parameter (b := b) hs (show (0:ℤ) < 1 by decide) with ⟨u,hu⟩ | h1
    · obtain ⟨x,⟨m,hm⟩,hx⟩ := (h.and hu).exists
      obtain ⟨t,ht⟩ := (hx m).exists
      exact False.elim (ht.not_ge (hm _))
    exact h1
  obtain ⟨hp,hn⟩ := (progressions_iff hs (by decide : (0:ℤ) < 1)).mp ok
  obtain ⟨v,⟨n,hne,hcov⟩,red,_⟩ := hp.family.size.exists_reduced _ (axes_full (I := I))
  obtain ⟨w,hw⟩ := (inverse_iff n v).mpr hcov
  refine ⟨n,v,w,hne,hw, eventually_all.mpr fun r => ?_⟩
  by_cases h0 : ∀ i, gram H v i i ≠ 0
  · have act : Active (gram H v) := ⟨gram_rule hp red,h0⟩
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image
      (fun k => (gram H v k k).natDegree) Finset.univ_nonempty
    obtain ⟨D,hD,hf⟩ := active_rule act (hp.transform v) (translated H b 1 (asVector r) v)
      i (fun k => hi k (Finset.mem_univ k))
    obtain ⟨M,hM⟩ := eventually_atTop.mp hf
    exact (eventually_ge_atTop M).mono fun _ h' => ⟨D,hD,fun a ha => hM a (h'.trans ha)⟩
  push Not at h0
  obtain ⟨i,hi⟩ := h0
  have e : pair H (v i) (v i) = 0 := hi
  have row (j : I) : gram H v i j = 0 := radical hs hp e (v j)
  have zero : translated H b 1 (asVector r) v i = 0 := by
    rw [translated,pair_comm hs,radical hs hp e,hn _ e,mul_zero,add_zero]
  exact Eventually.of_forall fun _ => ⟨1,one_pos,fun _ _ =>
    ⟨i,0,0,0,0,le_rfl,Or.inl (fun _ _ => by simp [zero,row])⟩⟩

end Squares.One.Search
