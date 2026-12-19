import CubicRealRows

/-! Normalize every disjunct and discharge both real-algebraic
interfaces. A test on the zero polynomial becomes a constant sign,
so even an inconsistent clause has no empty row. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Hyperreal RCF
variable {Γ : Type}

def clean (a : Atom Γ) : Atom Γ :=
  if a.2.support.Nonempty then a else (true,if a.1 then -1 else 1)

theorem clean_ne (a : Atom Γ) : (clean a).2 ≠ 0 := by
  unfold clean
  split
  · exact MvPolynomial.support_nonempty.mp ‹_›
  · cases a.1 <;> simp

theorem clean_same (a : Atom Γ) (y : Env Γ) :
    accepts (clean a).1 (read y (clean a).2) ↔ accepts a.1 (read y a.2) := by
  unfold clean
  by_cases h : a.2.support.Nonempty
  · simp only [h,ite_true]
  · simp only [h,ite_false]
    have he := not_ne_iff.mp (mt MvPolynomial.support_nonempty.mpr h)
    cases a.1 <;> simp [accepts,he]

variable [Fintype Γ]

def system (l : Clause Γ) : PowerSystem Γ where
  J := Fin l.length
  row j := rowOf (clean (l.get j)).2
  strict j := (clean (l.get j)).1

theorem system_spec (l : Clause Γ) (y : Env Γ) :
    (system l).polynomial (embed y) ↔ matchesAll l y := by
  have ij (j : Fin l.length) :
      (if (system l).strict j then 0 < ((system l).row j).laurent (embed y)
       else ((system l).row j).laurent (embed y) = 0) ↔
        accepts (l.get j).1 (read y (l.get j).2) := by
    rw [← clean_same (l.get j) y]
    simp only [system,row_eval,coe_pos,coe_eq_zero,accepts]
  constructor
  · intro h a ha
    obtain ⟨j,rfl⟩ := List.get_of_mem ha
    exact (ij j).mp (h j)
  · intro h j
    exact (ij j).mpr (h _ (l.get_mem j))

def normal (p : Formula Γ) : NormalForm p where
  K := Fin (clauses (compile p)).length
  clause k := system ((clauses (compile p)).get k)
  full _ _ := row_full _ (clean_ne _)
  coeff _ _ := row_coeff _
  distinct _ _ := row_distinct _
  spec := by
    intro y h
    let z := fun i => ArchimedeanClass.stdPart (y i)
    have he : embed z = y := embed_out h
    rw [← he,← clauses_spec (compile p) z]
    constructor
    · rintro ⟨l,hl,hm⟩
      obtain ⟨k,rfl⟩ := List.get_of_mem hl
      exact ⟨k,(system_spec _ z).mpr hm⟩
    · rintro ⟨k,hk⟩
      exact ⟨_,List.get_mem _ k,(system_spec _ z).mp hk⟩

def elimination : RCF.Elimination where
  toDecision := decision
  eliminate := normal

#print axioms elimination
end CubicMin.RealQE
