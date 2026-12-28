import Squares.Degree
import Squares.Universal

/-! The lower bound with exactly one constraint on independent variables,
without referring to auxiliary circuit equations in the theorem statement. -/

noncomputable section
namespace Squares

open MvPolynomial

variable {d e : ℕ}

def family (P : MP d) (i : Fin d) (n : ℕ) : MP d :=
  P + (6 * X (indexLift (.digit i)) - (n : MP d) * (6 * X (indexLift .one)))^2

def region (P : MP d) (bd : Bool) (t : Set ℤ) : Set (Coord d → ℤ) :=
  {z | paraboloid bd z ∧ eval z P ∈ t}

def PolySection (P : MP d) : Prop :=
  ∃ z : Coord d → Polynomial ℤ, z .t = z .x ^ 2 + z .m ^ 2 ∧
    eval₂Hom (Int.castRingHom (Polynomial ℤ)) z P = Polynomial.X

theorem form_family (C : Circuit d e) (n : ℕ) :
    family (C.fixed 6) C.input n = C.form 6 n := by
  rw [form_eq]
  simp [family, parameter]

theorem flat_image (C : Circuit d e) (n : ℤ) (bd : Bool) (s : Set ℤ) :
    unpack '' region (C.form 6 n) bd s = {z | z.On bd ∧ C.cubic 6 n z ∈ s} := by
  ext z
  constructor
  · rintro ⟨a,⟨ha,h⟩,rfl⟩
    rw [form_eval] at h
    exact ⟨(unpack_on _ _).mpr ha,h⟩
  · rintro ⟨h,hf⟩
    have he := unpack_pack z h.1
    refine ⟨pack z,⟨(unpack_on _ _).mp (by rwa [he]),?_⟩,he⟩
    rwa [form_eval,he]

theorem flat_finite (C : Circuit d e) (n : ℤ) (bd : Bool) (s : Set ℤ) :
    (region (C.form 6 n) bd s).Finite ↔ {z | z.On bd ∧ C.cubic 6 n z ∈ s}.Finite := by
  rw [← flat_image]
  exact ⟨fun h => h.image _, fun h => Set.Finite.of_finite_image h
    (Function.LeftInverse.injective pack_unpack).injOn⟩

theorem flat_hit (C : Circuit d e) (n : ℤ) (bd : Bool) (y : ℤ) :
    (region (C.form 6 n) bd {y}).Nonempty ↔ C.Hits 6 n bd y := by
  rw [← Set.image_nonempty (f := unpack), flat_image]
  rfl

theorem flat_section (C : Circuit d e) (hd : 2 ≤ d) (n : ℤ) :
    PolySection (C.form 6 n) ↔ C.Accepts n := by
  constructor
  · rintro ⟨a,ht,hf⟩
    rw [form_eval₂] at hf
    let f := Polynomial.evalRingHom (-1 : ℤ)
    let z := (unpack a).map f
    have hon : z.On true := by
      have h1 : z.s.v (.data .one) = 1 := by simp [z, Point.map, Table.map, unpack_one]
      have he : z.t = z.x ^ 2 + z.m ^ 2 := by
        change f (a .t) = f (a .x)^2 + f (a .m)^2
        rw [ht, map_add, map_pow, map_pow]
      exact ⟨h1,he.ge,fun _ => he⟩
    have hval : C.cubic 6 n z = -1 := by
      have hh := congrArg f hf
      rw [map_cubic] at hh
      simpa [f, z] using hh
    exact ((exact_image C hd (le_refl 6) n true (-1)).mp ⟨z,hon,hval⟩).resolve_left
      (by decide)
  · intro hn
    obtain ⟨z,hv,ht,h⟩ := Circuit.member_section hn 6
    exact ⟨pack z,ht,by rw [form_eval₂, unpack_pack z hv]; exact h⟩

/-- The same rank-two polynomial for equality and inequality. For each n
there is exactly one moving linear square in independent free coordinates.
Every other coefficient, the dimensions and the input position are fixed. -/
theorem polynomial_family {A : ℕ → Prop} (ha : REPred A) :
    ∃ (d : ℕ) (i : Fin d) (P : MP d), 2 ≤ d ∧ P.totalDegree ≤ 3 ∧ ∀ n : ℕ,
      (family P i n).totalDegree ≤ 3 ∧ (PolySection (family P i n) ↔ A n) ∧
      ∀ bd : Bool,
        (∀ y, (region (family P i n) bd {y}).Nonempty ↔ 0 ≤ y ∨ A n) ∧
        (∀ y, (region (family P i n) bd {y}).Finite ↔ ¬ A n) ∧
        ((∀ b, (region (family P i n) bd (Set.Iic b)).Finite) ↔ ¬ A n) ∧
        ((∀ b : ℤ, ∃ a, paraboloid bd a ∧ eval a (family P i n) < b) ↔ A n) := by
  obtain ⟨d,e,hd,C,hC⟩ := represents_re ha
  refine ⟨d,C.input,C.fixed 6,hd,fixed_degree _ _,fun n => ?_⟩
  rw [form_family, hC n]
  refine ⟨form_degree _ _ _,flat_section C hd _,fun bd => ⟨?_,?_,?_,?_⟩⟩
  · intro y
    rw [flat_hit]
    exact exact_image C hd le_rfl _ _ _
  · intro y
    rw [flat_finite]
    exact fibre_finite_iff C hd le_rfl _ _ _
  · simp only [flat_finite]
    exact coercive_iff C hd le_rfl _ _
  · constructor
    · intro h
      obtain ⟨a,ha,hf⟩ := h 0
      rw [form_eval] at hf
      by_contra hn
      exact hf.not_ge (nonmember_nonnegative hd le_rfl hn ((unpack_on _ _).mpr ha))
    · intro h b
      obtain ⟨a,ha,hf⟩ := (flat_hit C n bd (b-1)).mpr
        ((exact_image C hd le_rfl _ _ _).mpr (Or.inr h))
      exact ⟨a,ha,lt_of_eq_of_lt hf (by omega)⟩

theorem flat_undecidable :
    ∃ (d : ℕ) (i : Fin d) (P : MP d), P.totalDegree ≤ 3 ∧
      (∀ n : ℕ, (family P i n).totalDegree ≤ 3) ∧
      (¬ ComputablePred (fun n : ℕ => PolySection (family P i n))) ∧
      ∀ bd : Bool,
        (¬ ComputablePred (fun n : ℕ => ∃ a, paraboloid bd a ∧ eval a (family P i n) < 0)) ∧
        (¬ ComputablePred (fun n : ℕ => ∀ b : ℤ,
          ∃ a, paraboloid bd a ∧ eval a (family P i n) < b)) ∧
        (¬ ComputablePred (fun n : ℕ =>
          ∀ b, (region (family P i n) bd (Set.Iic b)).Finite)) := by
  obtain ⟨d,i,P,_,hp,h⟩ := polynomial_family stops_re
  refine ⟨d,i,P,hp,fun n => (h n).1,?_,fun bd => ⟨?_,?_,?_⟩⟩
  · exact fun hc => stops_undecidable (hc.of_eq fun n => (h n).2.1)
  · intro hc
    apply stops_undecidable
    apply hc.of_eq
    intro n
    have he := ((h n).2.2 bd).1
    constructor
    · rintro ⟨a,ha,hl⟩
      exact ((he _).mp ⟨a,ha,rfl⟩).resolve_left hl.not_ge
    · intro h'
      exact (((h n).2.2 bd).2.2.2.mpr h') 0
  · exact fun hc => stops_undecidable (hc.of_eq fun n => ((h n).2.2 bd).2.2.2)
  · intro hc
    apply stops_undecidable
    exact hc.not.of_eq fun n => by rw [((h n).2.2 bd).2.2.1, not_not]

end Squares
