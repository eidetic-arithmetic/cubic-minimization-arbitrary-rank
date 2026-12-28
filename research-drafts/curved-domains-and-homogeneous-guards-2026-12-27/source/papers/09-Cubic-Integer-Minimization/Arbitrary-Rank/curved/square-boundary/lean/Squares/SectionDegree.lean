import Squares.Section
import Squares.Coordinates
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators

/-! Degree of the explicit section, coefficient by coefficient over ℤ. -/

namespace Squares
open Polynomial

variable {d e : ℕ}

theorem degree_code {x : ℤ[X]} {a : Fin d → ℤ[X]} (hx : x.natDegree = 1)
    (ha : ∀ i, (a i).natDegree = 0) (j : ℕ) (hj : j ≤ d) :
    (code x a j).natDegree = d-j ∧ code x a j ≠ 0 := by
  induction hj using Nat.decreasingInduction with
  | self => simp [code_last x a d le_rfl]
  | of_succ j hj ih =>
    let k : Fin d := ⟨j,hj⟩
    have x0 := ne_zero_of_natDegree_gt (show 0 < x.natDegree by omega)
    have eq : (x * code x a (j+1)).natDegree = d-j := by
      rw [natDegree_mul x0 ih.2, hx, ih.1]
      omega
    have less : (a k).natDegree < (x * code x a (j+1)).natDegree := by
      rw [ha,eq]
      omega
    have deg : (code x a j).natDegree = d-j := by
      rw [show j = k.val from rfl, code_fin, natDegree_add_eq_left_of_natDegree_lt less]
      exact eq
    exact ⟨deg, ne_zero_of_natDegree_gt (show 0 < (code x a j).natDegree by omega)⟩

theorem degree_entries {a : Fin d → ℤ[X]} (ha : ∀ i, (a i).natDegree = 0) (i : Entry d) :
    (entries a i).natDegree = 0 := by
  cases i with
  | one => simp [entries]
  | digit i => exact ha i
  | prod i j =>
    exact Nat.eq_zero_of_le_zero ((natDegree_mul_le).trans (by simp [ha]))

theorem degree_cost {a : Fin d → ℤ[X]} (e : ℕ) (K : ℤ) (ha : ∀ i, (a i).natDegree = 0) :
    (cost e (K : ℤ[X]) a).natDegree = 0 := by
  have h (i : Report d e) : (chargeData a i).natDegree = 0 := by
    cases i with
    | small j =>
      cases j with
      | digit k => exact ha k
      | prod k l => exact degree_entries ha (.prod k l)
      | one => simp [chargeData, small]
    | _ => simp [chargeData]
  apply Nat.eq_zero_of_le_zero
  unfold cost
  apply natDegree_mul_le.trans
  rw [natDegree_pow, natDegree_intCast, mul_zero, zero_add]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => by rw [natDegree_pow, h, mul_zero]

theorem degree_lift {x : ℤ[X]} {a : Fin d → ℤ[X]} (hd : 1 ≤ d) (hx : x.natDegree = 1)
    (ha : ∀ i, (a i).natDegree = 0) :
    (∀ i, (pack (exactPoint x a) i).natDegree ≤ 3*d) ∧
    (pack (exactPoint x a) (.w (pos none 0))).natDegree = 3*d := by
  have hM := degree_code hx ha 0 (Nat.zero_le _)
  have hv (i : Slot d) : (fill x a i).natDegree ≤ d := by
    cases i with
    | data j => simp [fill,degree_entries ha]
    | horner i j =>
      rw [fill]
      apply natDegree_mul_le.trans
      rw [degree_entries ha, (degree_code hx ha j j.isLt.le).1]
      omega
    | lift i =>
      rw [fill]
      apply natDegree_mul_le.trans
      rw [hx, degree_entries ha]
      omega
  have hdm : (code x a 0).natDegree = d := hM.1
  have hp (i) : (code x a 0 * fill x a i).natDegree ≤ 2*d := by
    apply natDegree_mul_le.trans
    have := hv i
    omega
  constructor
  · intro i
    cases i with
    | x => simp [pack, exactPoint, hx]; omega
    | m => simp [pack, exactPoint, hdm]; omega
    | t =>
      simp only [pack, exactPoint]
      apply (natDegree_add_le _ _).trans
      rw [natDegree_pow, natDegree_pow, hx, hdm]
      omega
    | v i => exact (hv i.val).trans (by omega)
    | p i => exact (hp i).trans (by omega)
    | u i =>
      simp only [pack, exactPoint, products]
      exact natDegree_mul_le.trans (by have := hv i; omega)
    | q i | w i =>
      simp only [pack, exactPoint, products]
      exact natDegree_mul_le.trans (by have := hp i; omega)
    | pad => simp [pack, exactPoint]
  · change (code x a 0 * (code x a 0 * fill x a (pos none 0))).natDegree = 3*d
    rw [fill_pos]
    simp only [top, entries, one_mul, natDegree_mul hM.2 (mul_ne_zero hM.2 hM.2),
      natDegree_mul hM.2 hM.2, hdm]
    omega

theorem section_degree (e : ℕ) (K : ℤ) (a : Fin d → ℤ) (hd : 2 ≤ d) :
    let z := sectionPoint e (K : ℤ[X]) (fun i => (a i : ℤ[X])) X
    (∀ i, (pack z i).natDegree ≤ 3*d) ∧
    (pack z (.w (pos none 0))).natDegree = 3*d := by
  have ha : ∀ i, (a i : ℤ[X]).natDegree = 0 := fun i => natDegree_intCast _
  apply degree_lift (by omega) _ ha
  rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_X]
  rw [degree_cost e K ha, natDegree_X]
  decide

theorem sharp_section {C : Circuit d e} {n : ℤ} (hd : 2 ≤ d)
    (hn : C.Accepts n) (K : ℤ) :
    ∃ z : Coord d → ℤ[X], z .t = z .x^2 + z .m^2 ∧
      MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) z (C.form K n) = X ∧
      (∀ i, (z i).natDegree ≤ 3*d) ∧ (z (.w (pos none 0))).natDegree = 3*d := by
  obtain ⟨a,hin,hg⟩ := hn
  let a' := fun i => (a i : ℤ[X])
  let z := sectionPoint e (K : ℤ[X]) a' X
  have h1 : z.s.v (.data .one) = 1 := rfl
  refine ⟨pack z, rfl, ?_, section_degree e K a hd⟩
  rw [form_eval₂, unpack_pack z h1]
  apply right_inverse
  · exact congrArg (fun t : ℤ => (t : ℤ[X])) hin
  · intro j
    have hm (i : Entry d) : entries a' i = ((entries a i : ℤ) : ℤ[X]) := by
      cases i <;> simp [entries, a']
    have hj := congrArg (Int.castRingHom ℤ[X]) (hg j)
    simpa [Circuit.lin, map_sum, hm] using hj

end Squares
