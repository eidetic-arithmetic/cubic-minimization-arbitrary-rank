import CubicProofPages

/-! All citations in a node are tested against the portion of the supplied finite set below its record number. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {m v r z : A → ℕ} {hm : Knows A m}
  {x : (p : A) → Space (Fin (m p))}

theorem prior_test (hz : Knows A z) (hr : Knows A r) (hv : Knows A v)
    (hx : Vector D (Shape.fin hm) x) :
    Says D A (fun p => Cites D (prior (pages (z p)) (r p)) (v p) (x p)) := by
  let P (p : A) (i : Fin (count (z p))) :=
    atRow (z p) i < r p ∧ slot (atRow (z p) i) 0 = v p ∧
      (readSystem D (m p) (slot (atRow (z p) i) 2)).polynomial (x p)
  refine (Says.any (D := D) (P := P) (countKnown hz) ?_).congr fun p => ?_
  · intro B j i hi
    have hk := rowKnown (j.known hz) (i := i) hi
    exact (leKnown hk.succ (j.known hr)).both (pageTest hk (j.known hv) (hx.pull j))
  · constructor
    · rintro ⟨i,hi,ht⟩
      exact ⟨_,Finset.mem_filter.mpr ⟨mem_pages.mpr ⟨i,rfl⟩,hi⟩,ht⟩
    rintro ⟨u,hu,ht⟩
    obtain ⟨hu,hi⟩ := Finset.mem_filter.mp hu
    obtain ⟨i,rfl⟩ := mem_pages.mp hu
    exact ⟨i,hi,ht⟩

theorem verifiedProgram (hz : Knows A z) {T : A → Rule}
    (ht : ∀ {B : Context} (j : Pull D B A) (r : B → ℕ), Knows B r →
      Says D B (fun p => T (j p) (prior (pages (z (j p))) (r p)) (r p))) :
    Says D A (fun p => Verified (T p) (pages (z p))) := by
  simp only [Verified,pages,Finset.forall_mem_image,Finset.mem_univ,forall_true_left]
  refine Says.each (countKnown hz) ?_
  intro B j i hi
  exact ht j _ (rowKnown (j.known hz) (i := i) hi)

#print axioms prior_test
#print axioms verifiedProgram
end CubicMin.Machine.Powers
