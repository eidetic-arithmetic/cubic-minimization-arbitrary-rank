import Squares.FreeTest

/-! Recover the symmetric matrix and the exact linear price from samples
of the input evaluator. Each computed slice gives twice the original cost. -/

namespace Squares.One.Search
open Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]

def evenPoly (a : Curve) := ∃ p : ℤ[X], ∀ x, a x = 2 * eval x p

def Curve.half (a : Curve) (h : evenPoly a) : Curve where
  run x := a x / 2
  deg := a.deg
  ok := by
    obtain ⟨p,hp⟩ := h
    have e : C 2 * p = a.poly := poly_ext fun x => by rw [eval_mul,eval_C,eval_poly,hp]
    have d := (Classical.choose_spec a.ok).1
    change a.poly.natDegree ≤ a.deg at d
    rw [← e,natDegree_C_mul (by decide : (2:ℤ) ≠ 0)] at d
    exact ⟨p,d,fun x => by simp only [hp]; omega⟩

def axisZ (i j : I) : ℤ := if j=i then 1 else 0

theorem axis_value (G : I → I → ℤ) (b : I → ℤ) (c : ℤ) (i : I) (s : ℤ) :
    value G b c (s • axisZ i) = G i i*s*s + 2*b i*s + c := by
  simp [value,axisZ,mul_ite,ite_mul]
  ring

theorem pair_value (G : I → I → ℤ) (b : I → ℤ) (c : ℤ) (i j : I) :
    value G b c (axisZ i+axisZ j) =
      G i i + G i j + G j i + G j j + 2*(b i+b j) + c := by
  simp [value,axisZ,mul_add,Finset.sum_add_distrib,mul_ite]
  ring

namespace Cost
open Cubic Curve
variable (F : Input I) (h : Core F.base) (x t : Curve)

def sample (z : I → ℤ) := F.path (join x t fun j => k (z j))

omit [DecidableEq I] in
theorem sample_run (z : I → ℤ) (n : ℤ) :
    F.sample x t z n = F.base (x n) (t n) z := by
  have e : (fun i => join x t (fun j => k (z j)) i n) = join (x n) (t n) z := by
    funext i
    cases i <;> rfl
  exact congrArg F.run e

def firstSample (i : I) := F.sample x t (axisZ i) - F.sample x t (-axisZ i)

def secondSample (i j : I) :=
  F.sample x t (axisZ i+axisZ j) - F.sample x t (axisZ i) -
    F.sample x t (axisZ j) + F.sample x t 0

theorem reflect {G : I → I → ℤ} {b : I → ℤ} {c n : ℤ} (sy : ∀ j k, G j k = G k j)
    (e : ∀ v, value G b c v = 2*F.base (x n) (t n) v) :
    (∀ i, F.firstSample x t i n = 2*b i) ∧
    (∀ i j, F.secondSample x t i j n = G i j) ∧ 2*F.sample x t 0 n = c := by
  have aux (i : I) : 2*F.base (x n) (t n) (axisZ i) = G i i+2*b i+c := by
    simpa [e] using axis_value G b c i 1
  have neg (i : I) : 2*F.base (x n) (t n) (-axisZ i) = G i i-2*b i+c := by
    have eq := axis_value G b c i (-1)
    rw [e,neg_one_smul] at eq
    linarith
  have zero : 2*F.base (x n) (t n) 0 = c := by simpa [value] using (e 0).symm
  refine ⟨fun i => ?_,fun i j => ?_,by rw [sample_run,zero]⟩
  · simp only [firstSample,Curve.sub_run,sample_run]
    linarith only [aux i,neg i]
  · have a := pair_value G b c i j
    rw [e,sy j i] at a
    simp only [secondSample,Curve.sub_run,plus_run,sample_run]
    linarith only [a,aux i,aux j,zero]

include h in
omit [DecidableEq I] in
theorem exact_slice :
    ∃ (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (c : ℤ[X]), (∀ i j, G i j = G j i) ∧
      ∀ n v, value (matrixAt G n) (evalVec n b) (eval n c) v =
        2*F.base (x n) (t n) v := by
  obtain ⟨G,b,c,sy,e⟩ := h.slice x.poly t.poly
  refine ⟨G,b,c,sy,fun n v => ?_⟩
  simpa only [eval_poly,cost,one_mul,value,matrixAt,evalVec] using e n v

include h in
theorem evenFirst (i : I) : evenPoly (F.firstSample x t i) := by
  obtain ⟨G,b,c,sy,e⟩ := F.exact_slice h x t
  exact ⟨b i,fun n => (F.reflect x t (G := matrixAt G n)
    (fun j k => congrArg (eval n) (sy j k)) (e n)).1 i⟩

def onBase (h : Core F.base) (x t : Curve) : Family I where
  G := F.secondSample x t
  b i := (F.firstSample x t i).half (F.evenFirst h x t i)
  c := k 2 * F.sample x t 0
  symm i j n := by
    simp only [secondSample,Curve.sub_run,plus_run,add_comm (axisZ i)]
    ring

include h in
theorem base_val (n : ℤ) (z : I → ℤ) :
    (F.onBase h x t).val n z = 2*F.base (x n) (t n) z := by
  obtain ⟨G,b,c,sy,e⟩ := F.exact_slice h x t
  obtain ⟨price,mat,hc⟩ := F.reflect x t (G := matrixAt G n)
    (fun j k => congrArg (eval n) (sy j k)) (e n)
  have hp : (F.onBase h x t).priceAt n = evalVec n b := by
    funext i
    change F.firstSample x t i n / 2 = _
    rw [price]; omega
  have hm : (F.onBase h x t).row n = matrixAt G n :=
    funext fun i => funext (mat i)
  change (F.onBase h x t).c n = _ at hc
  rw [Family.val,hp,hm,← e,hc]

end Cost
end Squares.One.Search
