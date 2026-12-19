import CubicExplicitCompute

/-! Finite recursions for the exceptional-ratio and lower-bound constants, implemented as iterations with an accumulator. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine


def ratioStep (p : ℕ × ℕ) := (extend p.1,p.2+cut p.1)

theorem ratio_it (s b c : ℕ) : (ratioStep^[s] (b,c)).2 = c + ratios s b := by
  induction s generalizing b c with
  | zero => simp [ratios]
  | succ s ih =>
    rw [Function.iterate_succ_apply,ratioStep,ih,ratios]
    dsimp only
    omega

theorem ratio_comp : Computable ratioStep := by
  apply to_comp
  have h := know_id (ℕ × ℕ)
  have hh := compute_cut h.fst
  exact (h.fst.add (((Reads.const 2).mul h.fst).mul hh)).pair (h.snd.add hh)

variable {A : Context} {s b : A → ℕ}

theorem compute_ratios (hs : Knows A s) (hb : Knows A b) :
    Knows A (fun p => ratios (s p) (b p)) := by
  refine ((hs.pair (hb.pair (Reads.const 0))).map (iterate_comp ratio_comp)).snd.congr fun p => ?_
  exact (ratio_it (s p) (b p) 0).trans (zero_add _)

def lossStep (p : ℕ × ℕ × ℕ) :=
  let a := increment (p.1-1) p.2.1
  (p.1-1,p.2.1 + 2*a,p.2.2 + p.1*a)

theorem loss_it (s b c : ℕ) : (lossStep^[s] (s,b,c)).2.2 = c + loss s b := by
  induction s generalizing b c with
  | zero => simp [loss]
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    change (lossStep^[s] (s,b+2*increment s b,c+(s+1)*increment s b)).2.2 = _
    rw [ih,loss]
    omega

theorem loss_comp : Computable lossStep := by
  apply to_comp
  have h := know_id (ℕ × ℕ × ℕ)
  have t := h.fst.sub (Reads.const 1)
  have hh := (compute_ratios (t.add (Reads.const 2)) h.snd.fst).add
    ((Reads.const 2).mul h.snd.fst)
  exact t.pair ((h.snd.fst.add ((Reads.const 2).mul hh)).pair (h.snd.snd.add (h.fst.mul hh)))

theorem compute_loss (hs : Knows A s) (hb : Knows A b) :
    Knows A (fun p => loss (s p) (b p)) := by
  refine ((hs.pair (hs.pair (hb.pair (Reads.const 0)))).map
    (iterate_comp loss_comp)).snd.snd.congr fun p => ?_
  exact (loss_it (s p) (b p) 0).trans (zero_add _)

#print axioms compute_ratios
#print axioms compute_loss
end CubicMin.Explicit
