import CubicExplicitLookup
import CubicExplicitRegular

/-! Discharge the effective exponential-sum input from the single explicit Subspace Theorem statement. This construction works in every dialect satisfying the verified arithmetic interface. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Relation Machine.Powers UnitEstimate Hyperreal
open Fintype (card)


variable {C : Context} {s m b H : C → ℕ}

theorem compute_budget (hh : Knows C H) (hs : Knows C s) (hm : Knows C m) (hb : Knows C b) :
    Knows C (fun p => budget (H p) (s p) (m p) (b p)) := by
  have ht := ((Reads.const 2).mul (hs.mul hm.succ)).mul hh
  have hu := (((Reads.const 2).mul hs).mul hh).mul hb.succ
  exact ((hh.add hs.succ).add ht).add hu

theorem compute_limits (hh : Knows C H) (hs : Knows C s) (hm : Knows C m) (hb : Knows C b) :
    Knows C (fun p => exitBox (H p) (s p) (m p) (b p)) ∧
      Knows C (fun p => exceptions (H p) (s p) (m p) (b p)) := by
  have ht := compute_budget hh hs hm hb
  have hr := (Reads.const 1).add (hs.mul ((Reads.const 3).pow hh))
  exact ⟨((((compute_loss hs ht).add hr).add hh).mul (Reads.const 2)).mul hb.succ,
    ((compute_ratios hs ht).add hh).add hh⟩

abbrev UnitInput := ℕ × ℕ × ℕ × ℕ

def assemble (f : Request → ℕ) (g : ℕ × ℕ → ℕ) (p : UnitInput) :=
  let h := cap (f (p.1,p.2.1,p.2.2.1))
  let s := count p.2.2.1
  (exitBox h s p.1 p.2.2.2, g (h,exceptions h s p.1 p.2.2.2))

theorem assemble_comp {f : Request → ℕ} {g : ℕ × ℕ → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (assemble f g) := by
  apply to_comp
  have h := know_id UnitInput
  have hh := compute_cap ((h.fst.pair (h.snd.fst.pair h.snd.snd.fst)).map hf)
  obtain ⟨hc,he⟩ := compute_limits hh h.snd.snd.fst.first h.fst h.snd.snd.snd
  exact hc.pair ((hh.pair he).map hg)

theorem effective_units (A : EffectiveSubspace.Statement) (D : Dialect) :
    Nonempty (EffectiveUnits D) := by
  obtain ⟨f,hf,fe⟩ := lookup_table D
  obtain ⟨g,hg,ge⟩ := list_table D
  refine ⟨assemble f g,assemble_comp hf hg,?_⟩
  intro m a r b M h ha
  obtain ⟨hp,rfl⟩ := display_eq h
  obtain ⟨u,d,l,hc,he⟩ := (fe (m,a,r) hp).get
  obtain ⟨t⟩ := matched hc (base_entries hp) ha he
  let H := cap (f (m,a,r))
  have hl := ge (H,exceptions H (count r) m b)
  have hh := t.estimate A hc.data ha (b := b) (D := D) (v := g (H,exceptions H (count r) m b))
  rw [show card (readRow D m r).I = count r from Fintype.card_fin _] at hh
  exact hh hl

#print axioms effective_units
end CubicMin.Explicit
