import CubicOrbitCodes
import CubicEffectiveFrame
import CubicSieve
import CubicLogSystem

/-! Completeness of the coded sieve. The Galois construction is used only to prove eventual inclusion of one fixed test. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

namespace Powers.Refutations
open Filter Galois
variable {k n : ℕ} {κ : Type} [Fintype κ] {p : Model (Fin k) κ}
  {v : ℕ → Space (Fin k)} {y : Space (Fin k)} {U : Refutations D} {F : Frames.Effective D}

theorem chart (hy : p.Chart y) (hv : TrackV v y)
    (ht : ∀ᶠ b in along, U.Screens (F.atlas k) p.marked b (aff (v b))) :
    ∃ w, ZedV w ∧ p.K w ∧ p.F w = p.F y := by
  obtain ⟨d,z,hf⟩ := hy.flag
  obtain ⟨m,L,c,hc,hs⟩ := (Extension.lift hy.rational.marked).layout (hy.axis hf)
  let a := basisFor hs
  obtain ⟨r,w,N,ha,he⟩ := U.includes (F := F.atlas k) a
  have hp : ∀ᶠ b in along, U.Test (F.atlas k) c a.gen w N b (aff (v b)) :=
    (ht.and (eventually_nat r)).mono fun b hb => he b hb.2 _ hb.1
  have hr : ∀ j, AlgL (p.rows j) :=
    fun j _ hx => (hy.walls j).rat.alg (fun i => hx (some i))
  obtain ⟨u,hu,he',hb,hw⟩ := recover a ha (basis_envelope hs) (hy.axis hf) hf.real.hor
    (hy.directions hf) (hy.depth hf) (hy.tube hf) hc hy.free.aff hr (fun j => hy.deep j) hv.aff hp
  refine ⟨spatial u,fun i => hu (some i),fun j => (hw j).le,?_⟩
  have hh : aff (spatial u) = u := by
    have ht : u none = 1 := he'
    funext j
    cases j with
    | none => exact ht.symm
    | some _ => rfl
  rw [← hh,p.marked_aff,p.marked_aff] at hb
  linarith only [hb]

variable {q : Input n} {z : ℤ}

def Survives (U : Refutations D) (F : Frames.Effective D) (q : Input n) (z : ℤ) (b : ℕ) : Prop :=
  ∃ x, StdV x ∧ q.Stage z b x ∧
    ∀ ⦃k⦄ (s : Slice n k), s.Tested b → ∀ ⦃y⦄, StdV y → s.atPoint y = x →
      U.Screens (F.atlas k) (s.model q).marked b (aff y)

theorem survives (U : Refutations D) (F : Frames.Effective D) (hb : q.bounded)
    (hz : q.reaches z) (b) : U.Survives F q z b := by
  obtain ⟨x,hx,h⟩ := (Input.candidate_iff hb).mp hz
  refine ⟨x,hx.std,h.stage b,?_⟩
  intro k s _ y _ he
  exact U.screens (F.lattice k) rfl ((s.zed_iff y).mp (he.symm ▸ hx)).aff b

theorem reaches (hb : q.bounded) (hs : ∀ b, U.Survives F q z b) : q.reaches z := by
  choose u hu ht hh using hs
  obtain ⟨x,hx⟩ := of_std_trackV hu
  have h := Input.stage_limit hx (Eventually.of_forall ht)
  obtain ⟨k,s,y,he,hy,ha,hd⟩ := Slice.locate h.linear h.feasible
  have hx' : q.admissible (s.atPoint y) := he.symm ▸ h.feasible
  have hp : q.Preferred (s.atPoint y) := he.symm ▸ h.localMove
  have h0 : (s.model q).F y ≤ (z : ℝ*) := by rw [s.objective,he];exact h.cost
  have hc : (s.model q).Chart y := ⟨s.rational q,s.walls_integral q,s.grid_lower q ha hb,
    hd,hy,s.strict hy hx' hp,h.returns s he ha hd.inner.K,_,(Std.int z).lim,h0⟩
  obtain ⟨v,hv⟩ := trackV y
  have hr : ∀ᶠ b in along, U.Screens (F.atlas k) (s.model q).marked b (aff (v b)) := by
    filter_upwards [s.tested,((s.onTrack hv).eq hx).mp he] with b h1 h2
    exact hh b s h1 (hv.std b) h2
  obtain ⟨w,hw,hm,hf⟩ := chart hc hv hr
  exact s.reaches q z hw (s.feasible_move q ha hm) (hf.trans_le h0)

theorem sieve (U : Refutations D) (F : Frames.Effective D) (hb : q.bounded) (z) :
    q.reaches z ↔ ∀ b, U.Survives F q z b :=
  ⟨fun hz => U.survives F hb hz,reaches hb⟩

end Powers.Refutations

#print axioms Powers.Refutations.chart
#print axioms Powers.Refutations.sieve
end CubicMin.Machine
