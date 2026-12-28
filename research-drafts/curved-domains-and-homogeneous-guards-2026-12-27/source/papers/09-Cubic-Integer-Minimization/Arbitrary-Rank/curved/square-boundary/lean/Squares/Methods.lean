import Squares.Extract
import Squares.Minimum

/-!
Combining the structural trichotomy with finite certificates of a lower
bound. A second version of the certificate can additionally require all
sublevels finite. All searches use the original independent coordinates.
-/

namespace Squares.One.Search
open Polynomial Filter Set Curve Squares.One.Lattice

variable {J : Type} {D : Set (J → ℤ)} {F : Cost J}

def Nice (strict : Bool) (D : Set (J → ℤ)) (f : (J → ℤ) → ℤ) :=
  (∀ z ∈ D, 0 ≤ f z) ∧ (strict = true → Coercive D f)

theorem nice_sub (strict : Bool) (D : Set (J → ℤ)) (F : Cost J) (m : ℤ) :
    Nice strict D (F - Cost.const m).run ↔
      (∀ z ∈ D, m ≤ F z) ∧ (strict = true → Coercive D F.run) := by
  simp only [Nice,Coercive,Cost.sub_run,Cost.const_run,sub_nonneg]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro _
  constructor
  · intro h b
    apply (h (b-m)).subset
    exact fun _ a => ⟨a.1,sub_le_sub a.2 le_rfl⟩
  intro h b
  apply (h (b+m)).subset
  exact fun _ a => ⟨a.1,sub_le_iff_le_add.mp a.2⟩

def atVec (v : J → Curve) (t : ℤ) : J → ℤ := fun i => v i t

def Escape (D : Set (J → ℤ)) (F : Cost J) (v : J → Curve) :=
  (∀ n ≥ 0, atVec v n ∈ D) ∧ ∀ m, ∀ᶠ n in atTop, F (atVec v n) < m

def LevelPath (D : Set (J → ℤ)) (F : Cost J) (v : J → Curve) :=
  (∀ n ≥ 0, atVec v n ∈ D) ∧ atVec v 0 ≠ atVec v 1 ∧
    ∀ n ≥ 0, F (atVec v n) = F (atVec v 0)

theorem escape_iff : (∃ v, Escape D F v) ↔ Descent D F.run := by
  constructor
  · rintro ⟨v,a,b⟩
    have e (n) : evalVec n (fun i => (v i).poly) = atVec v n := by
      funext i
      simp [evalVec,atVec]
    exact ⟨fun i => (v i).poly,by simp only [e]; exact a,by simp only [e]; exact b⟩
  rintro ⟨v,a,b⟩
  exact ⟨fun i => ofPoly (v i),a,b⟩

theorem LevelPath.infinite {v : J → Curve} (h : LevelPath D F v) : ¬Coercive D F.run := by
  intro hc
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.2.1
  have fin := (hc (F (atVec v 0))).image fun w => w i
  have mem (n : ℤ) (hn : 0 ≤ n) :
      (v i) n ∈ (fun w => w i) '' {z ∈ D | F z ≤ F (atVec v 0)} :=
    ⟨atVec v n,⟨h.1 n hn,(h.2.2 n hn).le⟩,rfl⟩
  rcases poly_alternatives (v i).poly with hh|⟨c,eq⟩|hh
  · obtain ⟨m,hm⟩ := bddBelow_def.mp fin.bddBelow
    obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop 0).and (hh m)).exists
    rw [eval_poly] at lt
    exact lt.not_ge (hm _ (mem n hn))
  · apply hi
    change (v i) 0 = (v i) 1
    rw [← eval_poly,← eval_poly (v i) 1,eq,eval_C,eval_C]
  obtain ⟨m,hm⟩ := bddAbove_def.mp fin.bddAbove
  obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop 0).and (hh m)).exists
  rw [eval_poly] at lt
  exact lt.not_ge (hm _ (mem n hn))

theorem flat_level (h : Flat D F.run) : ∃ v, LevelPath D F v := by
  obtain ⟨v,c,hi,hv⟩ := h
  refine ⟨fun i => ofPoly (v i),fun n hn => (hv n hn).1,
    fun e => zero_ne_one (hi e),fun n hn => ?_⟩
  exact (hv n hn).2.trans (hv 0 le_rfl).2.symm

structure Method (D : Set (J → ℤ)) (F : Cost J) where
  structural : Resolved D F.run
  point : ∀ z, Decidable (z ∈ D)
  path : ∀ v : J → Curve, Seek (∀ n ≥ 0, atVec v n ∈ D)
  trial : ∀ strict m, Seek (Nice strict D (F - Cost.const m).run)

/-- Small monomials first, followed by the complete list at each stage. -/
def curves : Supply Curve where
  Idx n := Fin (n+1)
  finite _ := inferInstance
  get n i :=
    if hi : i.val < 6 then
      [k 0,var,var*var,-var,k 1,k (-1)].getD i.val (k 0)
    else book.get (n-6) (⟨i.val-6,by omega⟩ : Fin (n-6+1))
  covers a := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 (book.covers a)
    filter_upwards [eventually_ge_atTop (m+6)] with n hn
    obtain ⟨i,hi⟩ := hm (n-6) (by omega)
    change Fin (n-6+1) at i
    refine ⟨⟨i.val+6,by omega⟩,?_⟩
    simp only [show ¬ i.val+6 < 6 by omega,↓reduceDIte,Nat.add_sub_cancel]
    exact hi

namespace Method
variable [Fintype J] [DecidableEq J] (A : Method D F)

def floor (m : ℤ) : Seek (∀ z ∈ D, m ≤ F z) :=
  (A.trial false m).iff (by simp [nice_sub])

def falling (v : J → Curve) : Seek (Escape D F v) :=
  (A.path v).both (F.path v).falls

def descent : Seek (Unbounded D F.run) :=
  ((curves.vec J).some A.falling).iff (escape_iff.trans A.structural.unbounded_iff.symm)

def bounded : Seek (Bounded D F.run) := (Supply.coded ℤ).some A.floor

def below : Decidable (Unbounded D F.run) :=
  A.descent.decideBy (A.bounded.iff ⟨Bounded.excludes,fun h =>
    A.structural.lower (fun e => h e.unbounded)⟩)

def flat (v : J → Curve) : Seek (LevelPath D F v) :=
  (A.path v).both ((Seek.check (atVec v 0 ≠ atVec v 1)).both
    ((F.path v).eqRay (k (F (atVec v 0)))))

def small : Seek (Coercive D F.run) :=
  ((Supply.coded ℤ).some (A.trial true)).iff (by
    simp only [nice_sub,true_implies]
    refine ⟨fun ⟨_,_,h⟩ => h,fun h => ?_⟩
    obtain ⟨m,hm⟩ := h.bounded
    exact ⟨m,hm,h⟩)

def large : Seek (¬Coercive D F.run) :=
  (A.descent.either ((curves.vec J).some A.flat)).iff (by
    constructor
    · rintro (h|⟨v,h⟩)
      · exact fun e => e.bounded.excludes h
      exact h.infinite
    intro h
    by_cases e : Descent D F.run
    · exact .inl e.unbounded
    by_cases f : Flat D F.run
    · exact .inr (flat_level f)
    exact False.elim (h (A.structural.finite e f)))

def coercive : Decidable (Coercive D F.run) := A.small.decideBy A.large

end Method
end Squares.One.Search
