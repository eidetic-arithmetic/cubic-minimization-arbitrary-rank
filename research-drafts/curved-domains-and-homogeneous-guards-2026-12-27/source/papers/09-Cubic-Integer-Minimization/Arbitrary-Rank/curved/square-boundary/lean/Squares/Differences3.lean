import Squares.Decision

/-! Three successive differences test growth along a cubic ray. The
finite conditions are themselves integer quadratic families. -/

namespace Squares.One.Search
open Polynomial Curve

def Ready (c : ℤ) (f : ℤ → ℤ) :=
  c ≤ f 1 - f 0 ∧ 0 ≤ f 2 - 2*f 1 + f 0 ∧ 0 ≤ f 3 - 3*f 2 + 3*f 1 - f 0

theorem Ready.pays {f : ℤ → ℤ} {c : ℤ} (h : Ready c f) (deg : Has 3 f)
    (t : ℤ) (ht : 0 ≤ t) : f 0 + c*t ≤ f t := by
  let g := fun i => f i - f 0 - c*i
  have hg : Has 3 g := by
    obtain ⟨p,hp,ep⟩ := deg
    refine ⟨p - C (f 0) - C c * X,?_,fun x => ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le hp (by simp)))
        ((natDegree_C_mul_le _ _).trans (by simp)))
    simp only [g,ep,eval_sub,eval_mul,eval_C,eval_X]
  have e : signTrial 3 g 0 = true := by
    obtain ⟨a,b,d⟩ := h
    norm_num [signTrial,diff,g]; omega
  have k := hg.sign 0 e t ht
  unfold g at k
  omega

namespace Family
variable {I : Type} (F G : Family I)

def minus : Family I where
  G i j := F.G i j - G.G i j
  b i := F.b i - G.b i
  c := F.c - G.c
  symm i j x := by simp only [sub_run,F.symm i j,G.symm i j]

def scale (a : Curve) : Family I where
  G i j := a*F.G i j
  b i := a*F.b i
  c := a*F.c
  symm i j x := by simp only [prod_run,F.symm i j]

variable [Fintype I]

theorem minus_val (n) (v : I → ℤ) : (F.minus G).val n v = F.val n v - G.val n v := by
  simp only [val,value,minus,row,priceAt,sub_run,sub_mul,Finset.sum_sub_distrib]
  ring

theorem scale_val (a : Curve) (n) (v : I → ℤ) :
    (F.scale a).val n v = a n * F.val n v := by
  simp only [val,value,scale,row,priceAt,prod_run,mul_assoc,← Finset.mul_sum]
  ring

variable [DecidableEq I]

def translate (r : I → ℤ) := F.grid (fun i j => k (if i=j then 1 else 0)) r

theorem translate_val (r : I → ℤ) (n) (v : I → ℤ) :
    (F.translate r).val n v = F.val n (v + r) := by
  rw [translate,grid_val]
  congr 1
  funext i
  simp [atGrid,frame,mul_ite,add_comm]

def steps (c : ℤ) (f : ℤ → Family I) :
    Seek (∀ n ≥ 0, ∀ v, Ready c (fun i => (f i).val n v)) :=
  let a (i : ℤ) := (f (i+1)).minus (f i)
  let b (i : ℤ) := (a (i+1)).minus (a i)
  (((a 0).lower c).positive.both ((b 0).positive.both ((b 1).minus (b 0)).positive)).iff (by
    norm_num [a,b,Good,Low,lower_val,minus_val,Ready]
    constructor
    · rintro ⟨ha,hb,hc⟩ n hn v
      have e := ha n hn v
      have r := hb n hn v
      have t := hc n hn v
      omega
    intro h
    refine ⟨fun n hn v => ?_,fun n hn v => ?_,fun n hn v => ?_⟩ <;>
      obtain ⟨u,w,z⟩ := h n hn v <;> omega)

end Family
end Squares.One.Search
