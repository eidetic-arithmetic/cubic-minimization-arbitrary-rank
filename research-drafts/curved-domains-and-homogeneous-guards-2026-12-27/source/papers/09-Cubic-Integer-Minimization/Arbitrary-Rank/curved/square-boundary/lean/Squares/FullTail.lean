import Squares.Branch

/-!
A single period is enough to combine branchwise lower bounds. For proper
growth the bound is specified in advance. Fixed-fibre lines give the
exceptional witnesses.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

theorem glue_period {P : ℤ} (hP : 0 < P) {L : Filter ℤ} {R : ℤ → ℤ → Prop}
    (h : ∀ᶠ a in atTop, ∀ᶠ m in L, ∀ᶠ y in atTop, P ∣ y-a → R m y) :
    ∀ᶠ m in L, ∀ᶠ y in atTop, R m y := by
  obtain ⟨c,hc⟩ := eventually_atTop.mp h
  let S := Ico c (c+P)
  have hs : S.Finite := finite_Ico _ _
  have e : ∀ᶠ m in L, ∀ a ∈ S, ∀ᶠ y in atTop, P ∣ y-a → R m y :=
    hs.eventually_all.mpr (fun _ ha => hc _ ha.1)
  apply e.mono
  intro m hm
  have e' : ∀ᶠ y in atTop, ∀ a ∈ S, P ∣ y-a → R m y := hs.eventually_all.mpr hm
  apply e'.mono
  intro y hy
  have h0 := Int.emod_nonneg (y-c) hP.ne'
  have h1 := Int.emod_lt_of_pos (y-c) hP
  refine hy (c+(y-c)%P) ⟨by omega,by omega⟩ ⟨(y-c)/P,?_⟩
  have := Int.emod_add_mul_ediv (y-c) P
  omega

def line {I : Type} (v : I → ℤ) (i : I) : ℤ[X] := X * C (v i)

theorem eval_line {I : Type} (v : I → ℤ) (t : ℤ) : evalVec t (line v) = t • v := by
  funext i
  simp [line,evalVec]

namespace Problem
variable {I : Type} [Fintype I] {Q : Problem I}

theorem no_fall (h : ¬ Q.Escapes) {x : ℤ} (hx : 0 ≤ x) :
    ¬ Falls (cost Q.H Q.b Q.d x) := by
  rintro ⟨v,hv⟩
  apply h
  refine ⟨x,0,hx,le_rfl,line v,fun m => ?_⟩
  filter_upwards [hv (m-eval x Q.c)] with t ht
  rw [zero_mul,add_zero,val,eval_line]
  exact lt_sub_iff_add_lt.mp ht

theorem no_constant (h : ¬ Q.Flat) {x : ℤ} (hx : 0 ≤ x) :
    ¬ ConstantLine (cost Q.H Q.b Q.d x) := by
  rintro ⟨v,hv,he⟩
  apply h
  refine ⟨x,0,hx,le_rfl,line v,eval x Q.c,?_,?_⟩
  · intro s t hst
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    have u := congrFun (congrArg Prod.snd hst) i
    simp only [eval_line, Pi.smul_apply,smul_eq_mul] at u
    exact mul_right_cancel₀ hi u
  · intro t _
    rw [zero_mul,add_zero,val,eval_line,he,zero_add]

theorem progressions (h : ¬ Q.Escapes) : Progressions Q.H Q.b Q.d := by
  apply (parameter Q.symm Q.pos).resolve_left
  rintro ⟨v,hv⟩
  obtain ⟨x,hx,hn⟩ := (hv.and (eventually_ge_atTop 0)).exists
  exact no_fall h hn ⟨evalVec x v,hx⟩

theorem lower_tail (h : ¬ Q.Escapes) : ∀ᶠ m in atBot, ∀ᶠ y in atTop, Q.Above m y := by
  obtain ⟨P,hP,hb⟩ := Q.branches (progressions h)
  apply glue_period hP
  filter_upwards [hb,eventually_ge_atTop 0] with a ha h0
  exact (ha.behaviour h0 h).1

theorem high_tail (h : ¬ Q.Escapes) (hf : ¬ Q.Flat) (m : ℤ) :
    ∀ᶠ y in atTop, Q.Above m y := by
  obtain ⟨P,hP,hb⟩ := Q.branches (progressions h)
  suffices ∀ᶠ l in (pure m : Filter ℤ), ∀ᶠ y in atTop, Q.Above l y from by simpa using this
  apply glue_period hP
  filter_upwards [hb,eventually_ge_atTop 0] with a ha h0
  exact Eventually.of_forall ((ha.behaviour h0 h).2.resolve_left hf)

end Problem
end Squares.One
