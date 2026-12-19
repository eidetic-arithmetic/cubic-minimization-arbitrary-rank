import CubicComputeMinimum

/-! Compute the rational-threshold predicate directly from the optimizer including both infinite cases. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

open Powers

def below (z : ℕ) : Prop :=
  let q := (unpack z.unpair.1).2
  ∃ x, q.feasible x ∧ q.value x ≤ rational z.unpair.2

def compareResult (y a : ℕ) :=
  y.unpair.1 = 1 ∨ (y.unpair.1 ≠ 0 ∧ rational y.unpair.2.unpair.2 ≤ rational a)

theorem compare_spec {n} {q : Input n} {y : ℕ} (h : q.correct (readVerdict n y)) (a) :
    compareResult y a ↔ ∃ x, q.feasible x ∧ q.value x ≤ rational a := by
  unfold readVerdict at h
  split at h
  · rename_i hy
    simp only [compareResult,hy,zero_ne_one,ne_eq,not_true_eq_false,false_and,or_self]
    exact ⟨False.elim,fun ⟨x,hx,_⟩ => h ⟨x,hx⟩⟩
  split at h
  · rename_i _ hy
    obtain ⟨x,hx,hh⟩ := (show q.escapes from h) (rational a)
    exact iff_of_true (Or.inl hy) ⟨x,hx,hh.le⟩
  rename_i h0 h1
  obtain ⟨⟨hf,hb⟩,he⟩ := h
  rw [compareResult,he]
  exact ⟨fun h => ⟨_,hf,(h.resolve_left h1).2⟩,fun ⟨x,hx,hh⟩ => Or.inr ⟨h0,(hb x hx).trans hh⟩⟩

theorem Expr.rational {z : A → ℕ} (hz : Knows A z) :
    Expr D A (fun p => (Machine.rational (z p) : ℝ*)) :=
  ((Expr.signed hz.first).div (Expr.nat hz.second.succ)).congr fun _ => by
    simp [Machine.rational]

theorem Says.compare {y a : A → ℕ} (hy : Knows A y) (ha : Knows A a) :
    Says D A (fun p => compareResult (y p) (a p)) :=
  (Says.sameNat hy.first (Reads.const 1)).either
    ((Says.sameNat hy.first (Reads.const 0)).no.both
      (((Expr.rational hy.second.second).le (Expr.rational ha)).congr fun _ => Rat.cast_le))

theorem below_computable (U : Refutations D) (F : Frames.Effective D) : ComputablePred below := by
  obtain ⟨f,hf,h⟩ := optimizer_computable U F
  have hz := Reads.input Context.closed.data
  refine Says.closed (D := D) ?_
  exact (Says.compare (D := D) (A := Context.closed) (hz.first.map hf) hz.second).congr
    fun z => compare_spec (h z.unpair.1) z.unpair.2

def packBelow {n : ℕ} (q : Input n) (t : ℚ) := Nat.pair (packInput q) (rationalCode t)

theorem below_spec (U : Refutations D) (F : Frames.Effective D) :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ {n : ℕ} (q : Input n) (t : ℚ),
      f (packBelow q t) = true ↔ ∃ x, q.feasible x ∧ q.value x ≤ t := by
  obtain ⟨f,hf,he⟩ := ComputablePred.computable_iff.mp (below_computable U F)
  refine ⟨f,hf,?_⟩
  intro n q t
  refine (iff_of_eq (congrFun he _).symm).trans ?_
  unfold below packBelow
  dsimp only
  rw [Nat.unpair_pair,unpack_pack,rational_code]

#print axioms below_computable
#print axioms below_spec
end CubicMin.Machine
