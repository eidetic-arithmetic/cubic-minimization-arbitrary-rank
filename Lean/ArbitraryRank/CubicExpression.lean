import CubicDialect

/-! Algebra and logic on families of arithmetic circuits, including restriction to a known case. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {f g : A → ℝ*} {P Q : A → Prop} {n : A → ℕ}

theorem Expr.congr (h : Expr D A f) (he : ∀ p, f p = g p) : Expr D A g :=
  funext he ▸ h

theorem Says.congr (h : Says D A P) (he : ∀ p, P p ↔ Q p) : Says D A Q :=
  funext (fun p => propext (he p)) ▸ h

theorem Expr.nat (h : Knows A n) : Expr D A (fun p => (n p : ℝ*)) := by
  obtain ⟨F,hF,eF⟩ := h
  refine ⟨_,D.cnat.comp hF,fun p => ?_⟩
  rw [D.snat,eF]

theorem Expr.lit (h : Knows A n) : Expr D A (fun p => D.coeff (n p)) := by
  obtain ⟨F,hF,eF⟩ := h
  refine ⟨_,D.clit.comp hF,fun p => ?_⟩
  rw [D.slit,eF]

theorem Expr.const {x : ℝ*} (h : Alg x) : Expr D A (fun _ => x) := by
  obtain ⟨i,rfl⟩ := D.all _ h
  exact Expr.lit (Reads.const i)

theorem Expr.zero : Expr D A (fun _ => 0) := .const Alg.zero
theorem Expr.one : Expr D A (fun _ => 1) := .const Alg.one

theorem Expr.combine {op : ℝ* → ℝ* → ℝ*} {e : ℕ → ℕ → ℕ}
    (h : Expr D A f) (hg : Expr D A g) (hc : Computable₂ e)
    (he : ∀ i j v, D.val (e i j) v = op (D.val i v) (D.val j v)) :
    Expr D A (fun p => op (f p) (g p)) := by
  obtain ⟨F,hF,eF⟩ := h
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨_,hc.comp hF hG,fun p => ?_⟩
  rw [he,eF,eG]

theorem Expr.add (h : Expr D A f) (hg : Expr D A g) : Expr D A (fun p => f p + g p) :=
  h.combine hg D.cadd D.sadd

theorem Expr.sub (h : Expr D A f) (hg : Expr D A g) : Expr D A (fun p => f p - g p) :=
  h.combine hg D.csub D.ssub

theorem Expr.mul (h : Expr D A f) (hg : Expr D A g) : Expr D A (fun p => f p * g p) :=
  h.combine hg D.cmul D.smul

theorem Expr.neg (h : Expr D A f) : Expr D A (fun p => -f p) :=
  (Expr.zero.sub h).congr fun _ => zero_sub _

theorem Expr.inv (h : Expr D A f) : Expr D A (fun p => (f p)⁻¹) := by
  obtain ⟨F,hF,eF⟩ := h
  refine ⟨_,D.cinv.comp hF,fun p => ?_⟩
  rw [D.sinv,eF]

theorem Expr.div (h : Expr D A f) (hg : Expr D A g) : Expr D A (fun p => f p / g p) :=
  (h.mul hg.inv).congr fun _ => (div_eq_mul_inv ..).symm

theorem Expr.pow (h : Expr D A f) (hn : Knows A n) :
    Expr D A (fun p => f p ^ n p) := by
  obtain ⟨F,hF,eF⟩ := h
  let P (p : A) (i u : ℕ) := D.val u (A.env p) = f p ^ i
  refine loop (P := P) hn (Computable.const (D.nat 1))
    (step := fun x y => D.mul y.2 (F x)) ?_ ?_ ?_
  · exact (D.cmul.comp (Computable.snd.comp Computable.snd)
      (hF.comp Computable.fst)).to₂
  · intro p
    simp [P,D.snat]
  intro p i _ u hu
  unfold P at *
  rw [D.smul,hu,eF,pow_succ]

theorem Says.yes : Says D A (fun _ => True) :=
  Expr.one.congr fun _ => (bit_on trivial).symm

theorem Says.none : Says D A (fun _ => False) :=
  Expr.zero.congr fun _ => (bit_off id).symm

theorem Says.both (h : Says D A P) (hg : Says D A Q) : Says D A (fun p => P p ∧ Q p) :=
  Expr.congr (Expr.mul h hg) fun _ => bit_and ..

theorem Says.no (h : Says D A P) : Says D A (fun p => ¬P p) :=
  Expr.congr (Expr.one.sub h) fun _ => bit_not _

theorem Says.either (h : Says D A P) (hg : Says D A Q) : Says D A (fun p => P p ∨ Q p) :=
  (h.no.both hg.no).no.congr fun _ => by tauto

theorem Says.imp (h : Says D A P) (hg : Says D A Q) : Says D A (fun p => P p → Q p) :=
  (h.no.either hg).congr fun _ => by tauto

theorem Says.iff (h : Says D A P) (hg : Says D A Q) : Says D A (fun p => P p ↔ Q p) :=
  ((h.imp hg).both (hg.imp h)).congr fun _ => by tauto

theorem Says.ite (h : Says D A P) (hf : Expr D A f) (hg : Expr D A g)
    [DecidablePred P] : Expr D A (fun p => if P p then f p else g p) := by
  refine ((Expr.mul h hf).add (Expr.mul h.no hg)).congr fun p => ?_
  by_cases hh : P p <;> simp [bit,hh]

theorem Expr.pos (h : Expr D A f) : Says D A (fun p => 0 < f p) := by
  obtain ⟨F,hF,eF⟩ := h
  refine ⟨_,D.cpos.comp hF,fun p => ?_⟩
  rw [D.spos,eF]

theorem Expr.lt (h : Expr D A f) (hg : Expr D A g) : Says D A (fun p => f p < g p) :=
  (hg.sub h).pos.congr fun _ => sub_pos

theorem Expr.le (h : Expr D A f) (hg : Expr D A g) : Says D A (fun p => f p ≤ g p) :=
  (hg.lt h).no.congr fun _ => not_lt

theorem Expr.eq (h : Expr D A f) (hg : Expr D A g) : Says D A (fun p => f p = g p) :=
  ((h.le hg).both (hg.le h)).congr fun _ => le_antisymm_iff.symm

theorem Expr.ne (h : Expr D A f) (hg : Expr D A g) : Says D A (fun p => f p ≠ g p) :=
  (h.eq hg).no

theorem Expr.abs (h : Expr D A f) : Expr D A (fun p => |f p|) := by
  refine ((h.lt Expr.zero).ite h.neg h).congr fun p => ?_
  split
  · exact (abs_of_neg ‹_›).symm
  · exact (abs_of_nonneg (le_of_not_gt ‹_›)).symm

theorem Says.read {b : A → Bool} (h : Knows A b) : Says D A (fun p => b p = true) := by
  obtain ⟨F,hF,eF⟩ := h
  refine ⟨_,hF.cond (Computable.const (D.nat 1)) (Computable.const (D.nat 0)),fun p => ?_⟩
  rw [eF]
  cases he : b p <;> simp [D.snat,bit,he]

#print axioms Expr.pow
#print axioms Says.ite
end CubicMin.Machine
