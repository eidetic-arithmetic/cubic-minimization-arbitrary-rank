import Squares.GuardEval

/-! Verify identities of integer cost evaluators on the four-point
grid. Integral coefficients also let us exclude equality by a modulus. -/

namespace Squares.One.Search.Cost
open Curve
variable {I : Type} (F G : Cost I)

theorem respects {D : ℤ} {v w : I → ℤ} (h : ∀ i, v i ≡ w i [ZMOD D]) :
    F v ≡ F w [ZMOD D] := by
  obtain ⟨p,hp,ep⟩ := F.valid
  rw [ep,ep]
  clear ep hp
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q a b => rw [map_add,map_add]; exact a.add b
  | mul_X p i a =>
    rw [map_mul,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_X]
    exact a.mul (h i)

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem line (v : I → ℤ) (i : I) : Has 3 (fun x => F (Function.update v i x)) := by
  let z := fun j => if j=i then var else k (v j)
  have e (x : ℤ) : (fun j => z j x) = Function.update v i x := by
    funext j
    by_cases h : j=i <;> simp [z,h]
  have d : ∀ j, (z j).deg ≤ 1 := by
    intro j
    unfold z; split <;> first | exact Nat.zero_le _ | exact le_rfl
  simpa only [e,mul_one] using F.has_path z d

def same : Decidable (∀ z, F z = G z) :=
  decidable_of_iff (∀ z : I → Fin 4, (F-G) (fun i => (z i).val) = 0) (by
    have e : (∀ z : I → Fin 4, (F-G) (fun i => (z i).val) = 0) ↔
        (∀ v, (F-G) v = 0) := ⟨four_grid (F-G).line,fun h _ => h _⟩
    simpa only [sub_run,sub_eq_zero] using e)

def Excludes := ∃ d : ℤ, 0 < d ∧ ∀ v : I → Set.Ico 0 d, ¬d ∣ F (fun i => v i)

def excludes : Seek F.Excludes :=
  (Supply.coded ℤ).some fun d =>
    (Seek.check (0 < d)).both (Seek.check (∀ v : I → Set.Ico 0 d, ¬d ∣ F (fun i => v i)))

omit [DecidableEq I] [Fintype I] in
theorem Excludes.empty {F : Cost I} (e : F.Excludes) : allowed F true = ∅ := by
  obtain ⟨d,hd,h⟩ := e
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  let u (i : I) : Set.Ico 0 d := ⟨z i % d,Int.emod_nonneg _ hd.ne',Int.emod_lt_of_pos _ hd⟩
  have l := F.respects (D := d) (v := fun i => u i) (w := z)
    (fun i => show (z i % d) % d = z i % d by rw [Int.emod_emod])
  change F z = 0 at hz
  rw [hz] at l
  exact h u (Int.modEq_zero_iff_dvd.mp l)

end Squares.One.Search.Cost
