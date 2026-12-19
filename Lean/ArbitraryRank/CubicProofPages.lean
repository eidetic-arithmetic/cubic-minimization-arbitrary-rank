import CubicProofRecord
import CubicProofPolynomial

/-! Encoding and reading finite proof sets. Duplicates in the input list do not change the semantics. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



def pages (z : ℕ) : Book := Finset.univ.image (atRow z)

theorem mem_pages {z r : ℕ} : r ∈ pages z ↔ ∃ i, atRow z i = r := by
  simp [pages]

theorem pages_all (P : Book) : ∃ z, pages z = P := by
  obtain ⟨z,e,he⟩ := listing (fun i : ↥P => i.val)
  refine ⟨z,Finset.ext fun r => ?_⟩
  rw [mem_pages]
  constructor
  · rintro ⟨i,rfl⟩
    rw [he]
    exact (e i).property
  intro hr
  exact ⟨e.symm ⟨r,hr⟩,(he _).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩

variable {A B : Context} {D : Dialect} {m v r z : A → ℕ} {hm : Knows A m}
  {x : (p : A) → Space (Fin (m p))}

theorem slotKnown (hr : Knows A r) (k) : Knows A (fun p => slot (r p) k) :=
  hr.second.field (Reads.const k)

theorem eqKnown (hr : Knows A r) (hv : Knows A v) :
    Says D A (fun p => r p = v p) :=
  (Says.read (D := D) (A := A) (hr.testEq hv)).congr fun _ => beq_iff_eq

theorem leKnown (hr : Knows A r) (hv : Knows A v) :
    Says D A (fun p => r p ≤ v p) :=
  (Says.read (D := D) (A := A) (hr.testLe hv)).congr fun _ => decide_eq_true_iff

theorem pageTest (hr : Knows A r) (hv : Knows A v) (hx : Vector D (Shape.fin hm) x) :
    Says D A (fun p => slot (r p) 0 = v p ∧
      (readSystem D (m p) (slot (r p) 2)).polynomial (x p)) :=
  (eqKnown (slotKnown hr 0) hv).both (polynomialProgram (slotKnown hr 2) hx)

theorem citesProgram (hz : Knows A z) (hv : Knows A v) (hx : Vector D (Shape.fin hm) x) :
    Says D A (fun p => Cites D (pages (z p)) (v p) (x p)) := by
  simp only [Cites,pages,Finset.exists_mem_image,Finset.mem_univ,true_and]
  refine Says.any (countKnown hz) ?_
  intro B j i hi
  exact pageTest (rowKnown (j.known hz) (i := i) hi) (j.known hv) (hx.pull j)

#print axioms pages_all
#print axioms pageTest
#print axioms citesProgram
end CubicMin.Machine.Powers
