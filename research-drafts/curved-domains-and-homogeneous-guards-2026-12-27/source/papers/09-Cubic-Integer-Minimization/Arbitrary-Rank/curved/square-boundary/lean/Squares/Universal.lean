import Squares.Quadratics
import Squares.Images
import ArithRenorm.BookSpine.DPRM.DPRM
import ArithRenorm.BookSpine.DPRM.NormalForm
import Mathlib.Computability.Halting

/-!
# Unconditional passage from recursively enumerable predicates

The imported DPRM theorem is Cameron Freer's development, at the
ArithRenorm port pinned in the repository. Only the ordinary representation
theorem is needed for the Horner dichotomy. No uniqueness theorem is used.
-/

namespace Squares

variable {I : Type} {f : (I → ℤ) → ℤ}

theorem quad_pad (i : Fin 4 → I) :
    Quad (fun x : I → ℤ => padCost (x ∘ i)) := by
  simp [padCost, Fin.sum_univ_succ, pow_two]
  repeat' first | apply Quad.add | apply Quad.pair

/-- Nonnegativity by four signed squares for each original natural variable.
Auxiliary circuit values are signed. -/
theorem Built.signed [Fintype I] (i : I) (hf : Built f) :
    ∃ d e, 2 ≤ d ∧ ∃ C : Circuit d e, ∀ n : ℤ,
      C.Accepts n ↔ ∃ t : I → ℕ, (t i : ℤ) = n ∧ f (fun j => t j) = 0 := by
  classical
  obtain ⟨A,E,hA,hE,o,q,hq,hf⟩ := hf
  let instA := Fintype.ofFinite A
  let instE := Fintype.ofFinite E
  let D := (I ⊕ A) ⊕ (I × Fin 4)
  let orig : I → D := fun j => .inl (.inl j)
  let out : D := .inl (.inr o)
  let squares (j : I) (k : Fin 4) : D := .inr (j,k)
  let T : Option (I ⊕ E) → (D → ℤ) → ℤ
    | none, z => z out
    | some (.inl j), z => z (orig j) - padCost (z ∘ squares j)
    | some (.inr j), z => q j (z ∘ Sum.inl)
  have hT (j) : Quad (T j) := by
    rcases j with (_|(j|j))
    · exact .atom out
    · exact .sub (.atom (orig j)) (quad_pad (squares j))
    · exact (hq j).rename Sum.inl
  obtain ⟨d,e,hd,C,hC⟩ := makeCircuit (orig i) out (by
    intro he
    change (Sum.inl (Sum.inl i) : (I ⊕ A) ⊕ (I × Fin 4)) = Sum.inl (Sum.inr o) at he
    exact Sum.inl_ne_inr (Sum.inl.inj he)) T hT
  refine ⟨d,e,hd,C,fun n => (hC n).trans ?_⟩
  constructor
  · rintro ⟨z,hz,ht⟩
    let t (j : I) := (z (orig j)).toNat
    let w (j : A) := z (.inl (.inr j))
    have ht' (j) : (t j : ℤ) = z (orig j) := by
      apply Int.toNat_of_nonneg
      have hr : z (orig j) - padCost (z ∘ squares j) = 0 := ht (some (.inl j))
      rw [sub_eq_zero.mp hr]
      exact sumSq_nonneg _
    have eq : Sum.elim (fun j => (t j : ℤ)) w = z ∘ Sum.inl := by
      funext j
      cases j with
      | inl j => exact ht' j
      | inr => rfl
    refine ⟨t,(ht' i).trans hz,(hf _ _).mpr ⟨w,ht none,?_⟩⟩
    rw [eq]
    exact fun j => ht (some (.inr j))
  · rintro ⟨t,ht,h⟩
    obtain ⟨w,ho,hw⟩ := (hf _ _).mp h
    choose p hp using fun j => pad_exists (Int.natCast_nonneg (t j))
    let z : D → ℤ := Sum.elim (Sum.elim (fun j => (t j : ℤ)) w) (fun a => p a.1 a.2)
    refine ⟨z,ht,?_⟩
    rintro (_|(j|j))
    · exact ho
    · exact sub_eq_zero.mpr (hp j).symm
    · exact hw j

theorem represents_re {A : ℕ → Prop} (ha : REPred A) :
    ∃ d e, 2 ≤ d ∧ ∃ C : Circuit d e, C.Represents A := by
  obtain ⟨k,p,hp⟩ := (Hilbert10.dioph_iff_exists_fin_mvPolynomial
    (fun x : Fin 1 → ℕ => A (x 0))).mp (Hilbert10.REPred.dioph_nat ha)
  obtain ⟨d,e,hd,C,hC⟩ := (built_polynomial p).signed (Sum.inl 0)
  refine ⟨d,e,hd,C,fun n => ?_⟩
  rw [hC]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (hp (fun _ => n)).mp h
    refine ⟨Sum.elim (fun _ => n) w,rfl,?_⟩
    have hfun : (fun i => ((Sum.elim (fun _ : Fin 1 => n) w i : ℕ) : ℤ)) =
        Sum.elim (fun _ => (n : ℤ)) (fun i => (w i : ℤ)) := by
      funext i
      cases i <;> rfl
    simpa only [hfun] using hw
  · rintro ⟨t,ht,h⟩
    have hn : t (.inl 0) = n := by exact_mod_cast ht
    rw [← hn]
    apply (hp (fun i => t (.inl i))).mpr
    refine ⟨fun j => t (.inr j),?_⟩
    have hfun : Sum.elim (fun i => (t (.inl i) : ℤ)) (fun i => (t (.inr i) : ℤ)) =
        (fun i => (t i : ℤ)) := by
      funext i
      cases i <;> rfl
    simpa only [hfun] using h

/-- The same circuit, same dimension and same objective for all inputs, both domains. -/
theorem universal_images {A : ℕ → Prop} (ha : REPred A) :
    ∃ d e, 2 ≤ d ∧ ∃ C : Circuit d e, ∀ K : ℤ, 6 ≤ K → ∀ n : ℕ,
      (∀ bd : Bool,
       (∀ y, C.Hits K n bd y ↔ 0 ≤ y ∨ A n) ∧
       (C.Unbounded K n bd ↔ A n) ∧ (C.Coercive K n bd ↔ ¬ A n) ∧
       (∀ y, (C.fibre K n bd y).Finite ↔ ¬ A n) ∧
       (¬ A n → C.fibre K n bd 0 = {start d (fun _ => 0)})) ∧
      (A n → ∃ z : Point d (Polynomial ℤ),
        z.s.v (.data .one) = 1 ∧ z.t = z.x^2 + z.m^2 ∧
        C.cubic (K : Polynomial ℤ) (n : Polynomial ℤ) z = Polynomial.X) := by
  obtain ⟨d,e,hd,C,hC⟩ := represents_re ha
  refine ⟨d,e,hd,C,fun K hK n => ⟨fun bd => ?_,?_⟩⟩
  · rw [hC n]
    exact ⟨exact_image C hd hK _ bd, unbounded_iff C hd hK _ bd, coercive_iff C hd hK _ bd,
      fibre_finite_iff C hd hK _ bd, fun h => nonmember_unique hd hK h bd⟩
  · intro hn
    simpa only [Int.cast_natCast] using Circuit.member_section ((hC n).mp hn) K

def Stops (a : ℕ) : Prop := ((Denumerable.ofNat Nat.Partrec.Code a).eval 0).Dom

theorem stops_re : REPred Stops :=
  (Nat.Partrec.Code.eval_part.comp (Primrec.ofNat Nat.Partrec.Code).to_comp
    (Computable.const 0)).dom_re

theorem stops_undecidable : ¬ ComputablePred Stops := by
  rintro ⟨inst,h⟩
  apply ComputablePred.halting_problem 0
  have pre : ComputablePred (fun c : Nat.Partrec.Code => Stops (Encodable.encode c)) :=
    ⟨fun c => inst (Encodable.encode c), h.comp Computable.encode⟩
  simpa only [Stops, Denumerable.ofNat_encode] using pre

theorem undecidable :
    ∃ d e, 2 ≤ d ∧ ∃ C : Circuit d e, ∀ bd : Bool,
      (¬ ComputablePred (fun n : ℕ => C.Hits 6 n bd (-1))) ∧
      (¬ ComputablePred (fun n : ℕ => C.Unbounded 6 n bd)) ∧
      (¬ ComputablePred (fun n : ℕ => C.Coercive 6 n bd)) ∧
      (∀ y, ¬ ComputablePred (fun n : ℕ => (C.fibre 6 n bd y).Finite)) := by
  obtain ⟨d,e,hd,C,h⟩ := universal_images stops_re
  refine ⟨d,e,hd,C,fun bd => ⟨?_,?_,?_,?_⟩⟩
  · intro hc
    apply stops_undecidable
    exact hc.of_eq fun n => by rw [(h 6 le_rfl n).1 bd |>.1]; simp
  · intro hc
    exact stops_undecidable (hc.of_eq fun n => ((h 6 le_rfl n).1 bd).2.1)
  · intro hc
    apply stops_undecidable
    exact hc.not.of_eq fun n => by rw [((h 6 le_rfl n).1 bd).2.2.1, not_not]
  · intro y hc
    apply stops_undecidable
    exact hc.not.of_eq fun n => by rw [((h 6 le_rfl n).1 bd).2.2.2.1, not_not]

end Squares
