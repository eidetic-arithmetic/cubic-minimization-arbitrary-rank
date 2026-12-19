import CubicExplicitRootList
import CubicExplicitEnvelope
import CubicExplicitSeparation

/-! Turing-computable iteration and the budget functions used by the numerical arithmetic proofs. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine


def coded (α : Type) [Primcodable α] : Context := ⟨α,Encodable.encode,fun _ => 0⟩

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem know_id (α : Type) [Primcodable α] [Inhabited α] :
    Knows (coded α) (fun p : α => p) :=
  ⟨_,Computable.decode.option_getD (Computable.const default),fun x =>
    congrArg (fun a : Option α => a.getD default) (Encodable.encodek (α := α) x)⟩

theorem to_comp {f : α → β} (h : Knows (coded α) f) : Computable f := by
  obtain ⟨_,hc,he⟩ := h
  exact (hc.comp Computable.encode).of_eq he

theorem to_pred {P : α → Prop} {R : Dialect} (h : Says R (coded α) P) : ComputablePred P := by
  obtain ⟨f,hf,he⟩ := h
  refine ComputablePred.computable_iff.mpr
    ⟨_,R.cclose.comp (hf.comp Computable.encode),funext fun p => propext ?_⟩
  have hh : R.val (f (Encodable.encode p)) 0 = bit (P p) := he p
  rw [R.sclose,hh,bit_iff]

theorem find_table {P : α → ℕ → Prop} {R : Dialect}
    (h : Says R (coded (α × ℕ)) (fun p : α × ℕ => P p.1 p.2)) (he : ∀ p, ∃ n, P p n) :
    ∃ f : α → ℕ, Computable f ∧ ∀ p, P p (f p) :=
  ⟨_,Computable.find (to_pred h) he,fun p => Nat.find_spec (he p)⟩

theorem list_table (R : Dialect) :
    ∃ g : ℕ × ℕ → ℕ, Computable g ∧ ∀ p, FullList R p.1 p.2 (g p) := by
  refine find_table (R := R) (P := fun p : ℕ × ℕ => FullList R p.1 p.2) ?_
    (fun p => list_exists R _ _)
  have h := know_id ((ℕ × ℕ) × ℕ)
  exact list_program h.fst.fst h.fst.snd h.snd

theorem iterate_comp {f : α → α} (h : Computable f) :
    Computable (fun x : ℕ × α => f^[x.1] x.2) := by
  have ht : Computable₂ (fun _ : ℕ × α => fun y : ℕ × α => f y.2) :=
    (h.comp (Computable.snd.comp Computable.snd)).to₂
  refine (Computable.nat_rec Computable.fst Computable.snd ht).of_eq ?_
  rintro ⟨n,a⟩
  change Nat.rec a (fun _ t => f t) n = f^[n] a
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.rec_add_one,Function.iterate_succ_apply',ih]

variable {A : Context} {b d : A → ℕ}

theorem compute_cap (hb : Knows A b) : Knows A (fun p => cap (b p)) := by
  have ht := (hb.add (Reads.const 2)).pow hb.succ
  have hr := (Reads.const 1).add hb
  have hq := (hb.succ.mul (ht.pow (Reads.const 2))).mul hr
  have hp := ((Reads.const 2).mul hq).succ
  exact (ht.add (((hp.pow ht).pow ht).pow (Reads.const 2))).add (ht.mul (hr.add hb))

theorem compute_big (h : Knows A b) : Knows A (fun p => big (b p)) := by
  have u := ((Reads.const 16).mul (h.add h).succ).pow
    (((Reads.const 3).mul h).add (Reads.const 70))
  have v := (h.succ.pow (Reads.const 7)).mul (h.succ.pow (Reads.const 6))
  exact (Reads.const 2).pow (u.mul (v.mul ((h.succ.mul h.succ).succ.pow (Reads.const 7))))

theorem compute_cut (h : Knows A b) : Knows A (fun p => cut (b p)) := by
  have u := (compute_big h).add (((Reads.const 4).pow h).mul (h.succ.pow (Reads.const 2)))
  exact h.mul (u.mul ((((Reads.const 1).add h).add h).add h))

#print axioms list_table
#print axioms iterate_comp
#print axioms compute_cut
end CubicMin.Explicit
