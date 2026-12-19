import CubicPowerCases

/-! Decision by well-founded recursion. All recursive calls concern
one of the finitely many systems returned by real elimination. No
test for the existence of integer exponents is an input. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.PowerSystem
open RCF
variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}
  {s : PowerSystem ι} {P : Prop}

def finiteAny {α : Type} [Fintype α] {p : α → Prop} (test : ∀ i, Decidable (p i)) :
    Decidable (∃ i, p i) := @Fintype.decidableExistsFintype α p test _

def checkProof {p : P → Prop} (test : Decidable P)
    (yes : ∀ h, Decidable (p h)) : Decidable (∃ h, p h) :=
  match test with
  | .isTrue h => @decidable_of_iff (∃ k, p k) (p h)
      ⟨fun t => ⟨h,t⟩, fun ⟨_,t⟩ => t⟩ (yes h)
  | .isFalse h => .isFalse fun ⟨k,_⟩ => h k

def closedTest (R : Decision) (c : Check fun _ : Space Empty => P) : Decidable P :=
  decidable_of_iff _ (R.correct c)

abbrev Solve (d : SignDomain M) := ∀ s : PowerSystem ι, s.Clean d → Decidable (s.Feasible d)
abbrev Smaller (d : SignDomain M) := ∀ w : SignDomain M, w.degree < d.degree → Solve w

def Reduction.test (r : Reduction d P) (f : Solve d) : Decidable P :=
  @decidable_of_iff _ _ r.spec.symm (finiteAny fun i => f _ (r.clean i))

variable (R : Elimination) (h : LogEnvelope M) (hl : LogEntries M)
  (B : Bounds d s) (f : Smaller d)

def Bounds.cancelTest (hc : s.Clean d) : Decidable (B.Cancel hc) := by
  refine finiteAny fun j => ?_
  letI : DecidableEq (s.row j).I := Classical.decEq _
  refine finiteAny fun p => finiteAny fun a => ?_
  let k := hc.cut j p
  let r := reduce R hl.std (s.shift (hl.alg (d.representative_spec k.l a.val).2.1)) (k.domain h)
  exact (r.congr (k.hit_iff a.val h hl hc).symm).test (f _ (k.degree h))

variable [DecidableEq ι]
def Bounds.rayTest : Decidable (B.Rays h) := by
  have ht : Decidable s.Strict := Fintype.decidableForallFintype
  refine @instDecidableAnd _ _ ht (finiteAny fun e => ?_)
  exact checkProof (closedTest R.toDecision (Check.direction d (point_zed e))) fun hv =>
    (reduce R hl.std (s.leading (point e)) (d.enlarge h hv)).test (f _ (d.enlarge_lt h hv))

def step (U : UnitBounds) (S : RealLogIndependence) (hc : s.Clean d) : Decidable (s.Feasible d) :=
  let A := bounds R.toDecision U h hl hc
  @decidable_of_iff _ _ (A.cases_iff h S hl hc).symm
    (@instDecidableOr _ _ (closedTest R.toDecision (A.test hl))
      (@instDecidableOr _ _ (A.cancelTest R h hl f hc) (A.rayTest R h hl f)))

def search (U : UnitBounds) (S : RealLogIndependence) (d : SignDomain M) : Solve d :=
  fun _ hc => step R h hl (fun w _ => search U S w) U S hc
termination_by d.degree
decreasing_by assumption

def decideAt (U : UnitBounds) (S : RealLogIndependence) (s : PowerSystem ι) :
    Decidable (s.Feasible (SignDomain.start M)) := by
  have ha : s.Avoids (SignDomain.start M).U := fun _ _ => bot_le
  exact ((reduce R hl.std s (SignDomain.start M)).congr ha.projected).test
    (search R h hl U S _)

#print axioms search
#print axioms decideAt
end CubicMin.PowerSystem
