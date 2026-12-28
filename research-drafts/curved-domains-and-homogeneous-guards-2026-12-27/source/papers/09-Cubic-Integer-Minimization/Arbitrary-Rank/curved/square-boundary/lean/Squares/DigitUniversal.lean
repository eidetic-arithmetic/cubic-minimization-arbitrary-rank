import Squares.DigitImages
import Squares.Universal

/-!
A single signed polynomial of degree at most four suffices for the original
construction. This is the source polynomial, not the degree of the cost.
-/
noncomputable section
namespace Squares.Digits
variable {d e : ℕ}

def word : Entry d → Word d
  | .one => []
  | .digit i => [i]
  | .prod i j => [i,j]

theorem word_length (a : Entry d) : (word a).length ≤ 2 := by
  cases a <;> simp [word]

theorem word_value (v : Fin d → ℤ) (a : Entry d) : prod v (word a) = entries v a := by
  cases a <;> simp [prod, word, entries]

abbrev Terms (d e : ℕ) := Fin e × Entry d × Entry d

def index (d e : ℕ) := (Fintype.equivFin (Terms d e)).symm

def polynom (C : Circuit d e) : System d 4 where
  input := C.input
  pos := by decide
  e := 1
  m := Fintype.card (Terms d e)
  term i := word (index d e i).2.1 ++ word (index d e i).2.2
  degree i := by
    rw [List.length_append]
    exact Nat.add_le_add (word_length _) (word_length _)
  coeff _ i := C.coeff (index d e i).1 (index d e i).2.1 *
    C.coeff (index d e i).1 (index d e i).2.2

theorem polynomial_value (C : Circuit d e) (v : Fin d → ℤ) (l : Fin (polynom C).e) :
    (polynom C).lin (prod v) l = ∑ j, (C.lin (entries v) j)^2 := by
  let f (s : Terms d e) := C.coeff s.1 s.2.1 * C.coeff s.1 s.2.2 *
    prod v (word s.2.1 ++ word s.2.2)
  have eq : (polynom C).lin (prod v) l = ∑ s, f s := by
    rw [← (index d e).sum_comp f, System.lin]
    apply Finset.sum_congr
    · rfl
    intro i _
    simp [polynom, f]
  rw [eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type, Circuit.lin, sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have append : prod v (word a ++ word b) = entries v a * entries v b := by
    rw [← word_value, ← word_value]
    simp [prod]
  simp only [f, append, Int.cast_id]
  ring

theorem polynomial_solves (C : Circuit d e) (v : Fin d → ℤ) (n : ℤ) :
    (polynom C).Solves n v ↔ C.Solves n v := by
  simp only [System.Solves, Circuit.Solves, polynomial_value,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (C.lin (entries v) j)),
    Finset.mem_univ, forall_const, sq_eq_zero_iff]
  exact ⟨fun h => ⟨h.1,h.2 (0 : Fin 1)⟩, fun h => ⟨h.1,fun _ => h.2⟩⟩

theorem represents {A : ℕ → Prop} (h : REPred A) :
    ∃ d, 2 ≤ d ∧ ∃ P : System d 4, P.e = 1 ∧ ∀ n : ℕ, A n ↔ P.Accepts n := by
  obtain ⟨d,e,hd,C,hC⟩ := represents_re h
  refine ⟨d,hd,polynom C,rfl,fun n => ?_⟩
  rw [hC n, Circuit.Accepts, System.Accepts]
  exact exists_congr (fun v => (polynomial_solves _ v _).symm)

theorem universal_images {A : ℕ → Prop} (h : REPred A) :
    ∃ d, 2 ≤ d ∧ ∃ P : System d 4, P.e = 1 ∧ ∀ (n : ℕ) (bd : Bool),
      (∀ y, (P.fibre n bd y).Nonempty ↔ 0 ≤ y ∨ A n) ∧
      (P.Unbounded n bd ↔ A n) ∧ (P.Coercive n bd ↔ ¬ A n) ∧
      (∀ y, (P.fibre n bd y).Finite ↔ ¬ A n) ∧
      (¬ A n → P.fibre n bd 0 = {P.build 0 0 0}) := by
  obtain ⟨d,hd,P,he,ha⟩ := represents h
  refine ⟨d,hd,P,he,fun n bd => ?_⟩
  rw [ha]
  exact ⟨P.exact_image n bd, P.unbounded_iff n bd, P.coercive_iff n bd,
    P.fibre_finite_iff n bd, fun h => System.nonmember_unique h bd⟩

theorem undecidable :
    ∃ d, 2 ≤ d ∧ ∃ P : System d 4, P.e = 1 ∧ ∀ bd : Bool,
      (¬ ComputablePred (fun n : ℕ => (P.fibre n bd (-1)).Nonempty)) ∧
      (¬ ComputablePred (fun n : ℕ => P.Unbounded n bd)) ∧
      (¬ ComputablePred (fun n : ℕ => P.Coercive n bd)) ∧
      (∀ y, ¬ ComputablePred (fun n : ℕ => (P.fibre n bd y).Finite)) := by
  obtain ⟨d,hd,P,he,h⟩ := universal_images stops_re
  refine ⟨d,hd,P,he,fun bd => ⟨?_,?_,?_,?_⟩⟩
  · intro hc
    apply stops_undecidable
    exact hc.of_eq fun n => by rw [(h n bd).1]; simp
  · intro hc
    exact stops_undecidable (hc.of_eq fun n => (h n bd).2.1)
  · intro hc
    exact stops_undecidable (hc.not.of_eq fun n => by rw [(h n bd).2.2.1, not_not])
  · intro y hc
    exact stops_undecidable (hc.not.of_eq fun n => by rw [(h n bd).2.2.2.1, not_not])

end Squares.Digits
