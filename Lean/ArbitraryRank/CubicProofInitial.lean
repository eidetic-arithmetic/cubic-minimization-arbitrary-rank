import CubicProofInput
import CubicPowerDecision

/-! Connect arbitrary strict power signs on the given bases with the initial logarithmic sign system. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical
open Galois Hyperreal ArchimedeanClass


variable {D : Dialect} {m a l q : ℕ} {M : Op (Fin m)}

def positiveBases (D : Dialect) (m a : ℕ) :=
  ∀ i j, 0 < array D m m a i j

def logMatrix (D : Dialect) (m a : ℕ) (i j : Fin m) :=
  Real.log (ArchimedeanClass.stdPart (array D m m a i j))

def baseMap (D : Dialect) (m a : ℕ) := realOp (logMatrix D m a)

theorem base_display (hp : positiveBases D m a) : Displays (array D m m a) (baseMap D m a) := by
  intro i j
  have he : (↑(ArchimedeanClass.stdPart (array D m m a i j)) : ℝ*) = array D m m a i j :=
    (D.alg _).std
  have ht : 0 < ArchimedeanClass.stdPart (array D m m a i j) :=
    Hyperreal.coe_pos.mp (he.symm ▸ hp i j)
  rw [baseMap,realOp_unit]
  change exponential ↑(Real.log (ArchimedeanClass.stdPart (array D m m a i j))) = _
  rw [exponential_real,Real.exp_log ht,he]

theorem base_entries (hp : positiveBases D m a) : LogEntries (baseMap D m a) :=
  display_entry (base_display hp) (fun _ _ => D.alg _) (realOp_std _)

theorem from_table {Y : Fin m → Fin m → ℝ} (he : expTable Y = array D m m a) :
    positiveBases D m a ∧ baseMap D m a = realOp Y := by
  constructor
  · unfold positiveBases
    rw [← he]
    exact fun _ _ => Hyperreal.coe_pos.mpr (Real.exp_pos _)
  rw [baseMap]
  congr 1
  funext i j
  rw [logMatrix,← he,expTable,stdPart_coe,Real.log_exp]

def initial (D : Dialect) (m l q : ℕ) :=
  RCF.rawSystem (B := array D l m q) (fun _ _ => D.alg _)

def GoalSigns (D : Dialect) (m l q : ℕ) (y : Space (Fin m)) :=
  ∀ j, 0 < ∑ k, array D l m q j k * y k

theorem initial_pass (D : Dialect) (l q : ℕ) (x : Space (Fin m)) :
    (initial D m l q).Pass x ↔ GoalSigns D m l q (exponentiate x) := by
  simp only [initial,PowerSystem.Pass,RCF.rawSystem,PowerRow.eval,PowerRow.term,
    ite_true,coord_apply,GoalSigns,exponentiate]
  rfl

theorem initial_iff (hd : Displays (array D m m a) M) :
    SignQuery (array D m m a) (array D l m q) ↔ (initial D m l q).Feasible (SignDomain.start M) := by
  have he (z : Fin m → ℤ) (i) : exponentiate (M (zvec z)) i =
      ∏ j, array D m m a i j ^ z j := by
    rw [exponentiate,Elim.expand,exponential_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    change exponential ((z j : ℝ*) * M (unitV j) i) = _
    rw [mul_comm,exponential_int,hd]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨_,Submodule.mem_top,zvec_zed z,(initial_pass ..).mpr ?_⟩
    simpa only [GoalSigns,he] using hz
  rintro ⟨x,-,hx,hp⟩
  obtain ⟨z,rfl⟩ := hx.exact
  exact ⟨z,by simpa only [GoalSigns,he] using (initial_pass ..).mp hp⟩

#print axioms base_display
#print axioms base_entries
#print axioms from_table
#print axioms initial_iff
end CubicMin.Machine.Powers
