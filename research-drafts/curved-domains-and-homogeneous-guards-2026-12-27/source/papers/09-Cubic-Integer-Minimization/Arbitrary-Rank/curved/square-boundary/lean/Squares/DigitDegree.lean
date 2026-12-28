import Squares.DigitCoordinates
import Squares.DigitUniversal

/-! Degree certification and the theorem with no literal slot or auxiliary constraints. -/
noncomputable section
namespace Squares.Digits.System
open MvPolynomial
variable {d D : ℕ} {P : System d D}

private def Deg (p : P.MP) (r : ℕ) := p.totalDegree ≤ r
namespace Deg
variable {p q : P.MP} {r s : ℕ}

private theorem up (hp : Deg p r) (h : r ≤ s) : Deg p s := le_trans hp h

private theorem add (hp : Deg p r) (hq : Deg q r) : Deg (p+q) r :=
  (totalDegree_add _ _).trans (max_le hp hq)

private theorem sub (hp : Deg p r) (hq : Deg q r) : Deg (p-q) r :=
  (totalDegree_sub _ _).trans (max_le hp hq)

private theorem mul (hp : Deg p r) (hq : Deg q s) : Deg (p*q) (r+s) :=
  (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

private theorem sq (hp : Deg p r) : Deg (p^2) (r+r) := by
  rw [pow_two]
  exact hp.mul hp

private theorem int (n : ℤ) : Deg (n : P.MP) 0 := by
  have h : (n : P.MP) = (C n : P.MP) := by simp
  rw [h]
  exact (totalDegree_C n).le

private theorem var (i : P.Coord) : Deg (X i : P.MP) 1 := (totalDegree_X _).le

private theorem sum {I : Type} [Fintype I] (f : I → P.MP) (hf : ∀ i, Deg (f i) r) :
    Deg (∑ i, f i) r := totalDegree_finsetSum_le fun i _ => hf i

private theorem digit (i : P.Var) : Deg ((unpack X : P.Pt P.MP).f i) 1 := by
  simp only [unpack]
  split
  · exact var _
  · simp [Deg]

private theorem linear (a : Read (Start d D)) (i j : ℕ) :
    Deg (a.read (table (unpack X : P.Pt P.MP).f) i j) 1 := by
  induction a generalizing i j with
  | zero => simp [Read.read, Deg]
  | start s => exact digit _
  | add _ _ h k => exact (h i j).add (k i j)
  | sub _ _ h k => exact (h i j).sub (k i j)
  | scale c _ h => exact (int c).mul (h i j)
  | shift u v _ h => exact h (i+u) (j+v)

private theorem report (n : ℤ) (e : P.Err) :
    Deg (residual (n : P.MP) (unpack X : P.Pt P.MP).f e) 1 := by
  cases e with
  | next i j s => exact (digit _).sub (digit _)
  | cross i j s => exact ((digit _).add (digit _)).sub (digit _)
  | second b i s => exact (digit _).sub (digit _)
  | eqn b l => exact linear _ _ _
  | input => exact (digit _).sub ((int n).mul (digit _))

private theorem cost (i : Cost d D) :
    Deg (System.cost (X .m) (unpack X : P.Pt P.MP).f i) 1 := by
  cases i with
  | off =>
    have ht : Deg (2 : P.MP) 0 := by simpa using (int (P := P) 2)
    exact ht.mul ((var .m).sub (digit _))
  | scaled w =>
    have ht : Deg (16 : P.MP) 0 := by simpa using (int (P := P) 16)
    exact ht.mul (digit _)
  | _ => exact digit _

private theorem col (i : P.Col) : Deg (guard (unpack X : P.Pt P.MP) i) 3 := by
  have h : Deg (2 : P.MP) 0 := by simpa using (int (P := P) 2)
  have u := digit (P := P) (.inl (i,0))
  have v := digit (P := P) (.inl (i,1))
  have w := digit (P := P) (.inl (i,2))
  have lead := (var .t).mul u.sq
  have crossX := ((h.mul (var .x)).mul u).mul v
  have crossM := ((h.mul (var .m)).mul u).mul w
  exact ((((lead.sub crossX).sub crossM).add (v.sq.up (by decide))).add (w.sq.up (by decide)))

end Deg

theorem form_degree (P : System d D) (n : ℤ) : (P.form n).totalDegree ≤ 3 := by
  have h : Deg (128 : P.MP) 0 := by simpa using (Deg.int (P := P) 128)
  have gr := Deg.sum _ (Deg.col (P := P))
  have res := Deg.sum _ (fun i => (Deg.report (P := P) n i).sq)
  have cost := Deg.sum _ (fun i => (Deg.cost (P := P) i).sq)
  have pad := Deg.sum _ (fun i : Fin 4 => (Deg.digit (P := P) (.inr i)).sq)
  have e := h.sq.mul (gr.add (res.up (by decide)))
  exact ((e.add (cost.up (by decide))).add (pad.up (by decide))).sub
    ((Deg.var .m).up (by decide))

theorem fixed_degree (P : System d D) : P.fixed.totalDegree ≤ 3 := by
  have h : Deg (128 : P.MP) 0 := by simpa using (Deg.int (P := P) 128)
  have f : Deg (P.form 0) 3 := P.form_degree 0
  exact f.sub ((h.mul (Deg.var P.inputVar)).sq.up (by decide))

def region (Q : P.MP) (bd : Bool) (s : Set ℤ) :=
  {a | paraboloid bd a ∧ eval a Q ∈ s}

theorem flat_image (P : System d D) (n : ℤ) (bd : Bool) (s : Set ℤ) :
    unpack '' region (P.form n) bd s = {z : P.Pt ℤ | On bd z ∧ cubic n z ∈ s} := by
  ext z
  constructor
  · rintro ⟨a,⟨ha,h⟩,rfl⟩
    rw [form_eval] at h
    exact ⟨(unpack_on _ _).mpr ha,h⟩
  · rintro ⟨h,hf⟩
    have he := unpack_pack z h.1
    refine ⟨pack z,⟨(unpack_on _ _).mp (by rwa [he]),?_⟩,he⟩
    rwa [form_eval,he]

theorem flat_finite (P : System d D) (n : ℤ) (bd : Bool) (s : Set ℤ) :
    (region (P.form n) bd s).Finite ↔ {z : P.Pt ℤ | On bd z ∧ cubic n z ∈ s}.Finite := by
  rw [← flat_image]
  exact ⟨fun h => h.image _, fun h => Set.Finite.of_finite_image h
    (Function.LeftInverse.injective pack_unpack).injOn⟩

theorem polynomial_family {A : ℕ → Prop} (h : REPred A) :
    ∃ (d : ℕ) (P : System d 4) (Q : P.MP), P.e = 1 ∧ Q.totalDegree ≤ 3 ∧ ∀ n : ℕ,
      (P.family Q n).totalDegree ≤ 3 ∧ ∀ bd : Bool,
        (∀ y, (region (P.family Q n) bd {y}).Nonempty ↔ 0 ≤ y ∨ A n) ∧
        (∀ y, (region (P.family Q n) bd {y}).Finite ↔ ¬ A n) ∧
        ((∀ b, (region (P.family Q n) bd (Set.Iic b)).Finite) ↔ ¬ A n) ∧
        ((∀ b : ℤ, ∃ a, paraboloid bd a ∧ eval a (P.family Q n) < b) ↔ A n) := by
  obtain ⟨d,_,P,he,ha⟩ := represents h
  refine ⟨d,P,P.fixed,he,P.fixed_degree,fun n => ?_⟩
  rw [P.form_eq, ha]
  refine ⟨P.form_degree n,fun bd => ⟨?_,?_,?_,?_⟩⟩
  · intro y
    rw [← Set.image_nonempty (f := unpack), flat_image]
    exact P.exact_image n bd y
  · intro y
    rw [flat_finite]
    exact P.fibre_finite_iff n bd y
  · simp only [flat_finite]
    exact P.coercive_iff n bd
  · rw [← P.unbounded_iff n bd]
    constructor
    · intro h b
      obtain ⟨a,hp,hf⟩ := h b
      rw [form_eval] at hf
      exact ⟨_,(unpack_on _ _).mpr hp,hf⟩
    · intro h b
      obtain ⟨z,hp,hf⟩ := h b
      refine ⟨pack z,(unpack_on _ _).mp (by rwa [unpack_pack _ hp.1]), ?_⟩
      rwa [form_eval,unpack_pack _ hp.1]

end Squares.Digits.System
