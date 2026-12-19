import CubicProofGoal
import CubicProofStepProgram
import CubicProofAccept

/-! From the pointwise real checker to one total Turing-computable Boolean predicate on all dimensions, matrices and proof codes. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



namespace EffectiveUnits
variable {D : Dialect} {A : Context} (U : EffectiveUnits D)

theorem acceptProgram {m a l q z : A → ℕ} (hm : Knows A m) (ha : Knows A a)
    (hl : Knows A l) (hq : Knows A q) (hz : Knows A z) :
    Says D A (fun p => U.Accept (m p) (a p) (l p) (q p) (z p)) := by
  have hp := positiveProgram D hm ha
  let P (p : A) := Verified (U.rule (baseMap D (m p) (a p)) (a p)) (pages (z p))
  have ht : Says D A (fun p => positiveBases D (m p) (a p) → P p) := by
    refine hp.guarded ?_
    intro B j hg
    let u : Data D B := ⟨_,_,j.known hm,j.known ha,fun p => baseMap D (m (j p)) (a (j p)),
      fun p => base_display (hg p),fun p => base_entries (hg p)⟩
    exact U.bookProgram u (j.known hz)
  refine (hp.both (ht.both (rootProgram D hm hl hq hz))).congr fun p => ?_
  exact ⟨fun h => ⟨h.1,h.2.1 h.1,h.2.2⟩,fun h => ⟨h.1,fun _ => h.2.1,h.2.2⟩⟩

abbrev Query := ℕ × ℕ × ℕ × ℕ × ℕ
def codes : Context := ⟨Query,Encodable.encode,fun _ => 0⟩
def accepts (x : Query) := U.Accept x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem comp : ComputablePred U.accepts := by
  have h : Knows codes (fun x : Query => x) :=
    ⟨_,Computable.decode.option_getD (Computable.const default),fun x =>
      congrArg (fun a : Option Query => a.getD default)
        (Encodable.encodek (α := Query) x)⟩
  have hs : Says D codes U.accepts :=
    U.acceptProgram h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd.fst h.snd.snd.snd.snd
  obtain ⟨f,hf,he⟩ := hs
  refine ComputablePred.computable_iff.mpr
    ⟨_,D.cclose.comp (hf.comp Computable.encode),funext fun p => propext ?_⟩
  have hh : D.val (f (Encodable.encode p)) 0 = bit (U.accepts p) := he p
  rw [D.sclose,hh,bit_iff]

end EffectiveUnits

#print axioms EffectiveUnits.acceptProgram
#print axioms EffectiveUnits.comp
end CubicMin.Machine.Powers
