import Squares.Universal

/-! Put a dummy zero in the units position of the Horner code.
Hence every multiple of the lattice step gives two multiples. -/
namespace Squares
variable {d e : ℕ}

def upEntry : Entry d → Entry (d+1)
  | .one => .one
  | .digit i => .digit i.succ
  | .prod i j => .prod i.succ j.succ

def Circuit.prepend (C : Circuit d e) : Circuit (d+1) e where
  input := C.input.succ
  coeff j a := ∑ b, if upEntry b = a then C.coeff j b else 0

theorem prepend_lin (C : Circuit d e) (a : Fin (d+1) → ℤ) (j : Fin e) :
    C.prepend.lin (entries a) j = C.lin (entries (a ∘ Fin.succ)) j := by
  simp only [Circuit.lin,Circuit.prepend,Int.cast_id,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  cases b <;> rfl

theorem prepend_solve (C : Circuit d e) (a : Fin (d+1) → ℤ) (n : ℤ) :
    C.prepend.Solves n a ↔ C.Solves n (a ∘ Fin.succ) := by
  simp only [Circuit.Solves,prepend_lin]
  rfl

theorem prepend_accepts (C : Circuit d e) (n : ℤ) : C.prepend.Accepts n ↔ C.Accepts n := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,(prepend_solve _ _ _).mp h⟩
  rintro ⟨a,ha⟩
  refine ⟨Fin.cons 0 a,(prepend_solve _ _ _).mpr ?_⟩
  simpa [Function.comp_def] using ha

def Circuit.ZeroStart (C : Circuit d e) : Prop :=
  ∀ n, C.Accepts n → ∃ a, C.Solves n a ∧ ∀ x : ℤ, code x a 0 = x * code x a 1

theorem prepend_zero (C : Circuit d e) : C.prepend.ZeroStart := by
  intro n ha
  obtain ⟨a,hs⟩ := (prepend_accepts _ _).mp ha
  refine ⟨Fin.cons 0 a,(prepend_solve _ _ _).mpr ?_,fun x => ?_⟩
  · simpa [Function.comp_def] using hs
  simpa using code_fin x (Fin.cons 0 a) (0 : Fin (d+1))

theorem re_zero {A : ℕ → Prop} (ha : REPred A) :
    ∃ d e, 2 ≤ d ∧ ∃ C : Circuit d e, C.Represents A ∧ C.ZeroStart := by
  obtain ⟨d,e,hd,C,hC⟩ := represents_re ha
  exact ⟨d+1,e,by omega,C.prepend,fun n => (hC n).trans (prepend_accepts _ _).symm,
    prepend_zero _⟩

end Squares
