import Squares.Plans

/-! Unconstrained minimization as a graph calculation. The extra square
keeps every added coordinate bounded on each fixed sublevel. -/

namespace Squares.One.Search
open Set Curve Cubic
variable {I : Type} [Fintype I] [DecidableEq I]

def forgetBase (I : Type) [Fintype I] : Route (Var I) I :=
  Route.ofAdd (fun z i => z (.free i)) (by intros; funext i; simp)

def padded (F : Cost I) : Cost.Input I :=
  F.after (forgetBase I) + Cost.monom 1 [.x,.x] (by simp)

omit [DecidableEq I] in
theorem pad_val (F : Cost I) (z) :
    padded F z = F (fun i => z (.free i)) + z .x ^ 2 := by
  simp only [padded,Cost.add_run,Cost.monom_run,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,one_mul,sq]
  rfl

omit [DecidableEq I] in
theorem pad_nice (F : Cost I) (strict : Bool) :
    Nice strict (Cost.graphSet I (k 0)) (padded F).run ↔ Nice strict univ F.run := by
  constructor
  · rintro ⟨lo,hi⟩
    constructor
    · intro z _
      have h := lo (join 0 0 z) rfl
      rw [pad_val] at h
      simpa [join] using h
    intro s m
    apply ((hi s m).image (forgetBase I).run).subset
    intro z hz
    refine ⟨join 0 0 z,⟨rfl,?_⟩,rfl⟩
    rw [pad_val]
    simpa [join] using hz.2
  rintro ⟨lo,hi⟩
  constructor
  · intro z _
    rw [pad_val]
    exact add_nonneg (lo _ trivial) (sq_nonneg _)
  intro s m
  apply (((finite_Icc (-m) m).prod (hi s m)).image
    (fun w => join w.1 0 w.2)).subset
  intro z hz
  let u := fun i => z (.free i)
  have low := lo u trivial
  have hs := hz.2
  rw [pad_val] at hs
  change F u + z .x ^ 2 ≤ m at hs
  have h : -m ≤ z .x ∧ z .x ≤ m := by
    by_cases e : z .x ≤ -1
    · constructor <;> nlinarith
    by_cases d : 1 ≤ z .x
    · constructor <;> nlinarith
    have eq : z .x = 0 := by omega
    constructor <;> nlinarith
  refine ⟨(z .x,u),⟨h,trivial,by change F u ≤ m; nlinarith⟩,?_⟩
  have ht : z .t = 0 := hz.1
  funext i
  cases i
  · rfl
  · exact ht.symm
  · rfl

def Plan.whole (I : Type) [Fintype I] [DecidableEq I] :
    Plan (univ : Set (I → ℤ)) where
  inhabited := .isTrue ⟨0,trivial⟩
  test F strict := (((padded F).graph (k 0)).nice strict).iff (pad_nice F strict)

end Squares.One.Search
