import CubicQArithmetic

/-! Computable operations on real expressions, including total reciprocal and strict signs. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open RealQE (flag sg sg_neg sg_pos)
variable {A B C : Zone}

variable {f g : A → ℝ} {P Q : A → Prop}

def turn (a : Frac) : Frac := (times a.2 a.1,times a.1 a.1)

theorem computable_turn : Numeric turn :=
  fun h => (c_times h.snd h.fst).pair (c_times h.fst h.fst)

theorem valid_turn {v a x} (h : valid v a x) (hn : read v a.1 ≠ 0) : valid v (turn a) x⁻¹ := by
  obtain ⟨_,rfl⟩ := h
  simp only [valid,turn,read_times,inv_div]
  exact ⟨mul_self_pos.mpr hn,mul_div_mul_right _ _ hn⟩

theorem Expr.inv (h : Expr A f) : Expr A (fun p => (f p)⁻¹) := by
  refine h.splitSign (fn := Inv.inv) turn (fun _ => (pzero,pone)) turn
    computable_turn (fun _ => Reads.const _) computable_turn
    (fun hv hn => valid_turn hv hn.ne) ?_ (fun hv hn => valid_turn hv hn.ne')
  rintro v a _ ⟨_,rfl⟩ he
  simp [valid,he]

theorem Expr.div (h : Expr A f) (k : Expr A g) : Expr A (fun p => f p / g p) :=
  (h.mul k.inv).congr fun _ => (div_eq_mul_inv ..).symm

theorem Expr.neg (h : Expr A f) : Expr A (fun p => -f p) :=
  (zero.sub h).congr fun _ => zero_sub _

theorem Expr.pos (h : Expr A f) : Says A (fun p => 0 < f p) := by
  refine h.splitSign (fn := fun x => flag (0 < x)) (fun _ => (pzero,pone))
    (fun _ => (pzero,pone)) (fun _ => (pone,pone))
    (fun _ => Reads.const _) (fun _ => Reads.const _) (fun _ => Reads.const _) ?_ ?_ ?_
  · rintro v a _ ⟨ha,rfl⟩ hn
    simp [valid,flag,(div_neg_of_neg_of_pos hn ha).not_gt]
  · rintro v a _ ⟨_,rfl⟩ hn
    simp [valid,flag,hn]
  · rintro v a _ ⟨ha,rfl⟩ hn
    simp [valid,flag,div_pos hn ha]

theorem Says.no (h : Says A P) : Says A (fun p => ¬P p) :=
  (Expr.one.sub h).congr fun p => by by_cases he : P p <;> simp [flag,he]

theorem Says.and (h : Says A P) (g : Says A Q) : Says A (fun p => P p ∧ Q p) :=
  (Expr.mul h g).congr fun p => by
    by_cases hp : P p <;> by_cases hq : Q p <;> simp [flag,hp,hq]

theorem Says.or (h : Says A P) (g : Says A Q) : Says A (fun p => P p ∨ Q p) :=
  (h.no.and g.no).no.congr fun _ => by tauto

theorem Says.imp (h : Says A P) (g : Says A Q) : Says A (fun p => P p → Q p) :=
  (h.no.or g).congr fun _ => by tauto

theorem Says.iff (h : Says A P) (g : Says A Q) : Says A (fun p => P p ↔ Q p) :=
  ((h.imp g).and (g.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

theorem Expr.lt (h : Expr A f) (k : Expr A g) : Says A (fun p => f p < g p) :=
  (k.sub h).pos.congr fun _ => sub_pos

theorem Expr.le (h : Expr A f) (k : Expr A g) : Says A (fun p => f p ≤ g p) :=
  (k.lt h).no.congr fun _ => not_lt

theorem Expr.eq (h : Expr A f) (k : Expr A g) : Says A (fun p => f p = g p) :=
  ((h.le k).and (k.le h)).congr fun _ => le_antisymm_iff.symm

theorem Says.branch (h : Says A P) [∀ p, Decidable (P p)] (a : Expr A f) (b : Expr A g) :
    Expr A (fun p => if P p then f p else g p) :=
  ((Expr.mul h a).add (Expr.mul h.no b)).congr fun p => by
    by_cases hp : P p <;> simp [flag,hp]

theorem Expr.sign (h : Expr A f) : Expr A (fun p => sg (f p)) := by
  refine (Expr.sub h.pos h.neg.pos).congr fun p => ?_
  rcases lt_trichotomy (f p) 0 with hn|hn|hn
  · simp [sg_neg hn,flag,hn,hn.not_gt]
  · simp [hn,flag]
  · simp [sg_pos hn,flag,hn,hn.not_gt]

#print axioms Expr.inv
#print axioms Expr.pos
#print axioms Says.branch
#print axioms Expr.sign
end CubicMin.Machine.QE
