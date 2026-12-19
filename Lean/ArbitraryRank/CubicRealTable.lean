import CubicRealBox
import CubicUnitTest
import CubicUnitSigns

/-! The complete arithmetic contribution of an orbit to a stage
is a finite table, indexed by a box of integer points. No chosen
real variable occurs in an arithmetic sign query. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RCF
variable {Γ ι β κ : Type} [Fintype β] {f : Marked ι}
  {c : Cover f β} {W : κ → Form ι} {G : c.Group} {b : ℕ}

structure Table (G : c.Group) (W : κ → Form ι) (b : ℕ) where
  read : (ι → Small b) → Bool
  spec : ∀ d, read d = true ↔ G.Hit W (point d)

/-- Sign decision on the specified matrix of bases. It is only
requested on matrices arising from compatible algebraic arrays. -/
structure PowerDecision (A : β → β → ℝ*) where
  run : {κ : Type} → [Fintype κ] → (B : κ → β → ℝ*) → (∀ j k, Alg (B j k)) → Bool
  spec : ∀ {κ : Type} [Fintype κ] (B : κ → β → ℝ*) (h : ∀ j k, Alg (B j k)),
    run B h = true ↔ SignQuery A B

def table [Fintype κ] (a : c.UnitBasis) (Q : PowerDecision a.bases)
    (hw : ∀ j, AlgL (W j)) (b : ℕ) : Table a.group W b where
  read d := Q.run (fun j k => W j ((c.d k).A (point d))) (c.alg_coeff hw (point_zed d))
  spec d := (Q.spec ..).trans (a.hit W (point d)).symm

theorem alg_lead (c : Cover f β) : AlgMap c.lead := by
  intro v hv
  rw [Cover.lead_apply]
  exact AlgV.sum fun i _ => (c.alg i).1 hv

variable [Fintype ι] [DecidableEq ι] [Fintype κ] {x y : Space Γ → Space ι}

def Tuple.accept (a : Tuple x) (v : Tuple y) (hw : ∀ j, AlgL (W j)) (t : Table G W b) :
    Check fun u => G.Accept W b (x u) (y u) := by
  let h := Check.each fun j => Expr.zero.lt ((a.map (alg_lead c)).form (hw j))
  let d := Check.each fun i : ι → Small b =>
    (v.eq (lit (point_zed i).rat.alg)).imp (h.imp (Check.value (t.read i)))
  refine (((v.box b).imp (v.zbox b)).both d).congr fun u _ => ⟨?_,?_⟩
  · rintro ⟨h₁,h₂⟩ hb
    have hz := (h₁ hb).1
    refine ⟨hz,fun hpos => ?_⟩
    obtain ⟨i,hi⟩ := point_of hz hb
    rw [← hi]
    exact (t.spec i).mp (h₂ i hi.symm hpos)
  · refine fun h => ⟨fun hb => ⟨(h hb).1,hb⟩,fun i he hp => ?_⟩
    apply (t.spec i).mpr
    rw [← he]
    exact (h (he.symm ▸ point_box i)).2 hp

#print axioms Tuple.accept
end CubicMin.RCF
