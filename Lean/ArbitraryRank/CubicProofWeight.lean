import CubicProofEvaluate
import CubicProofForm
import CubicRelWord

/-! The exponential of an arbitrary integral form on the hidden logarithm matrix is an explicit character on the input columns. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {m : ℕ} {M : Op (Fin m)} {l : Form (Fin m)}

def weights (M : Op (Fin m)) (l : Form (Fin m)) (j : Fin m) :=
  exponential (l (M (unitV j)))

theorem weights_pos (M : Op (Fin m)) (l : Form (Fin m)) : ∀ j, 0 < weights M l j :=
  fun _ => exponential_pos _

theorem weights_alg (hm : LogEntries M) (hl : IntL l) : AlgV (weights M l) := by
  intro j
  unfold weights
  rw [← character_exp hl]
  exact alg_character hl (hm.alg (unitV_zed _))

theorem weights_word (M : Op (Fin m)) (l : Form (Fin m)) (z : Fin m → ℤ) :
    Relation.word (weights M l) z = exponential (l (M (zvec z))) := by
  have he : zvec z = ∑ i, (z i : ℝ*) • unitV i := (unitV_sum (zvec z)).symm
  rw [he,map_sum,map_sum,exponential_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,mul_comm,exponential_int]
  rfl

variable {A : Context} {D : Dialect} {r s : A → ℕ}

theorem Data.weight (q : Data D A) (hr : Knows A r) :
    Vector D q.axes (fun p => weights (q.M p) (linear (q.m p) (r p))) := by
  intro B j i hi
  refine (monoProgram (j.known hr) ((q.pull j).column (k := i) hi)).congr fun p => ?_
  exact mono_exp _ _

theorem Data.ratio (q : Data D A) (hr : Knows A r) (hs : Knows A s) :
    Vector D q.axes (fun p => weights (q.M p) (linear (q.m p) (r p) - linear (q.m p) (s p))) := by
  intro B j i hi
  refine (((q.weight hr) j i hi).div ((q.weight hs) j i hi)).congr fun p => ?_
  exact (exponential_sub _ _).symm

#print axioms weights_alg
#print axioms weights_word
#print axioms Data.ratio
end CubicMin.Machine.Powers
