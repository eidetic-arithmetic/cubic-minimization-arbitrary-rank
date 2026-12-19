import CubicAtlas
import CubicSearch

/-! From the single-stage real feasibility test to the original integer
optimization problem. This is a relative theorem. The stage evaluator
is required to decide just one finite real problem, and the frame
hypothesis is required only on time-one integer inputs. -/

set_option autoImplicit false
namespace CubicMin
open Filter
variable {n : ℕ} {p : Input n} {z : ℤ} {D : FrameAtlas} {A : Galois.Listing}
  {U : Galois.Supply}

namespace Input

def Survives (p : Input n) (A : Galois.Listing) (U : Galois.Supply)
    (D : FrameAtlas) (z : ℤ) (b : ℕ) : Prop :=
  ∃ x, StdV x ∧ p.Stage z b x ∧
    ∀ ⦃k⦄ (s : Slice n k), s.Tested b → ∀ ⦃y⦄, StdV y → s.atPoint y = x →
      Galois.Screens A U D (s.model p) b y

theorem survives (A : Galois.Listing) (U : Galois.Supply) (hD : D.Lattice)
    (hb : p.bounded) (hz : p.reaches z) (b) : p.Survives A U D z b := by
  obtain ⟨x,hx,h⟩ := (candidate_iff hb).mp hz
  refine ⟨x,hx.std,h.stage b,?_⟩
  intro k s _ y _ he
  exact Galois.screens hD ((s.zed_iff y).mp (he.symm ▸ hx)) A U _ b

/-- There is no assumption of arithmetic regularity of a limit point.
The frame information comes from bounded tests on real matrices. -/
theorem reaches_of_survives (hb : p.bounded) (hs : ∀ b, p.Survives A U D z b) :
    p.reaches z := by
  choose u hu ht hh using hs
  obtain ⟨x,hx⟩ := of_std_trackV hu
  have h := stage_limit hx (Eventually.of_forall ht)
  obtain ⟨k,s,y,he,hy,ha,hd⟩ := Slice.locate h.linear h.feasible
  have hx' : p.admissible (s.atPoint y) := he.symm ▸ h.feasible
  have hp : p.Preferred (s.atPoint y) := he.symm ▸ h.localMove
  have h0 : (s.model p).F y ≤ (z : ℝ*) := by rw [s.objective,he];exact h.cost
  have hc : (s.model p).Chart y := ⟨s.rational p,s.walls_integral p,s.grid_lower p ha hb,
    hd,hy,s.strict hy hx' hp,h.returns s he ha hd.inner.K,_,(Std.int z).lim,h0⟩
  obtain ⟨v,hv⟩ := trackV y
  have hr : ∀ᶠ b in along, Galois.Screens A U D (s.model p) b (v b) := by
    filter_upwards [s.tested,((s.onTrack hv).eq hx).mp he] with b h1 h2
    exact hh b s h1 (hv.std b) h2
  obtain ⟨w,hw,hm,hf⟩ := Galois.recover hc hv hr
  exact s.reaches p z hw (s.feasible_move p ha hm) (hf.trans_le h0)

theorem sieve (A : Galois.Listing) (U : Galois.Supply) (hD : D.Lattice)
    (hb : p.bounded) (z) : p.reaches z ↔ ∀ b, p.Survives A U D z b :=
  ⟨fun hz => survives A U hD hb hz,reaches_of_survives hb⟩

end Input

/-- This interface only concerns the specified stage. No arithmetic
statement on the original reachability problem is required. -/
structure StageEvaluator (A : Galois.Listing) (U : Galois.Supply) (D : FrameAtlas) where
  run : {n : ℕ} → Input n → ℤ → ℕ → Bool
  spec : ∀ {n} (p : Input n) z b, run p z b = true ↔ p.Survives A U D z b

def StageEvaluator.negative (R : StageEvaluator A U D) (hD : D.Lattice) : NegativeTests where
  run p z b := !(R.run p z b)
  spec p hb z := by
    rw [Input.sieve A U hD hb,not_forall]
    exact exists_congr fun b => by rw [← R.spec, Bool.not_eq_true',Bool.not_eq_true]

def solve (E : EscapeTest) (R : StageEvaluator A U D) (hD : D.Lattice) (p : Input n) : Verdict n :=
  optimize E (R.negative hD) p

theorem solve_correct (E : EscapeTest) (R : StageEvaluator A U D)
    (hD : D.Lattice) (p : Input n) : p.correct (solve E R hD p) :=
  optimize_correct E (R.negative hD) p

#print axioms Input.sieve
#print axioms solve_correct
end CubicMin
