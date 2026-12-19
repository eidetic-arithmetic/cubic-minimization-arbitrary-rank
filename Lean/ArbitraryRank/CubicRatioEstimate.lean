import CubicUnitNumberField
import CubicTableGap

/-! Transfer finite ratios back to the real logarithms of the sign
procedure. A possible ratio is retained only when it is the
exponential of a real logarithm of an algebraic number. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.UnitEstimate
open Hyperreal ArchimedeanClass
variable {K J : Type} [Field K] [Fintype J] {M : Op J} {r : PowerRow J}
  {t : Table K r.I J} {f : K →+* ℝ}

theorem Represents.sum (h : Represents r M t f) (z) (s : Finset r.I) :
    embed f (∑ j ∈ s, t.vec z j) = ∑ j ∈ s, r.term (M (zvec z)) j := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => h.term z i

theorem Represents.regular (h : Represents r M t f) (z) :
    Regular (t.val z) ↔ r.Regular (M (zvec z)) := by
  unfold Regular PowerRow.Regular
  simp only [← h.sum,Table.vec,map_ne_zero_iff (embed f) (embed f).injective]

theorem islog {a : ℝ*} (hs : Std a) (ha : Alg (exponential a)) : IsRealLog a := by
  refine ⟨stdPart a,hs.symm,?_⟩
  rw [← exponential_real,show ↑(stdPart a) = a from hs]
  exact ha

theorem log_inj {a b : ℝ*} (ha : IsRealLog a) (hb : IsRealLog b)
    (h : exponential a = exponential b) : a = b := by
  obtain ⟨u,rfl,-⟩ := ha
  obtain ⟨v,rfl,-⟩ := hb
  rw [exponential_real,exponential_real,coe_eq_coe] at h
  exact congrArg _ (Real.exp_injective h)

theorem log_finite {s : Set ℝ*} (hs : s.Finite) :
    {u | IsRealLog u ∧ exponential u ∈ s}.Finite := by
  have h : (exponential '' {u | IsRealLog u ∧ exponential u ∈ s}).Finite :=
    hs.subset (by rintro _ ⟨u,hu,rfl⟩;exact hu.2)
  exact h.of_finite_image fun _ ha _ hb => log_inj ha.1 hb.1

theorem ratios (H : TableRatios) (hl : LogEntries M) (ha : ∀ i, r.a i ≠ 0) :
    ∃ E : Finset ℝ*, (∀ a ∈ E, IsRealLog a) ∧ ∀ x, ZedV x → ¬r.Regular (M x) →
      ∃ i j, i ≠ j ∧ (r.l i - r.l j) (M x) ∈ E := by
  classical
  obtain ⟨K,_,_,f,t,h⟩ := representation hl ha
  obtain ⟨E,hE⟩ := H t
  let q := fun p : r.I × r.I × E => embed f ((p.2.2.val : Kˣ) : K) * (r.a p.2.1 / r.a p.1)
  have hf := log_finite (Set.finite_range q)
  refine ⟨hf.toFinset,fun _ hu => (hf.mem_toFinset.mp hu).1,fun x hx hn => ?_⟩
  obtain ⟨z,rfl⟩ := hx.exact
  obtain ⟨i,j,hij,hu⟩ := hE z (fun hr => hn ((h.regular z).mp hr))
  refine ⟨i,j,hij,hf.mem_toFinset.mpr ⟨?_,⟨(i,j,⟨_,hu⟩),?_⟩⟩⟩
  · apply islog
    · rw [LinearMap.sub_apply]
      have hz := hl.std hx.std
      exact ((r.int i).rat.std hz).sub ((r.int j).rat.std hz)
    rw [LinearMap.sub_apply,exponential_sub]
    exact (exp_alg hl r i hx).div (exp_alg hl r j hx)
  · change embed f (((t.val z i / t.val z j : Kˣ) : K)) * (r.a j / r.a i) = _
    rw [Units.val_div_eq_div_val,map_div₀,show embed f (t.val z i) = _ from h.term z i,
      show embed f (t.val z j) = _ from h.term z j,PowerRow.term,PowerRow.term,
      LinearMap.sub_apply,exponential_sub]
    have h₁ := ha i
    have h₂ := ha j
    have h₃ := (exponential_pos (r.l j (M (zvec z)))).ne'
    field_simp

#print axioms ratios
end CubicMin.UnitEstimate
