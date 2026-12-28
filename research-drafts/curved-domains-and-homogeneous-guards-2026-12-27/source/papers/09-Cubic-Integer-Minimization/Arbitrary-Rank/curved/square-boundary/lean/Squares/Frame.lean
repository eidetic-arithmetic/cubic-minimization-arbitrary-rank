import Squares.Model
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
A polynomial change of columns is allowed to have any nonzero constant
index. A certificate of spanning up to a constant survives a replacement
whose coefficient on its own column is a nonzero integer.
-/
noncomputable section
namespace Squares.One
open Polynomial
variable {I W : Type} [Fintype I] [AddCommGroup W] [Module ℤ[X] W]

def combination (v : I → W) (a : I → ℤ[X]) := ∑ i, a i • v i

def Covers (N : ℤ) (v : I → W) :=
  ∀ x : W, ∃ b : I → ℤ[X], combination v b = C N • x

def Full (v : I → W) := ∃ N : ℤ, N ≠ 0 ∧ Covers N v

theorem subtract (v : I → W) (a b : I → ℤ[X]) :
    combination v (fun i => a i - b i) = combination v a - combination v b := by
  simp only [combination, sub_smul, Finset.sum_sub_distrib]

theorem scale (v : I → W) (t : ℤ[X]) (a : I → ℤ[X]) :
    combination v (fun i => t * a i) = t • combination v a := by
  simp only [combination, mul_smul, Finset.smul_sum]

theorem replace_span [DecidableEq I] {v : I → W} {N c : ℤ}
    (hv : Covers N v) (k : I) (r : I → ℤ[X]) (hr : r k = C c) :
    Covers (c*N) (Function.update v k (combination v r)) := by
  intro x
  obtain ⟨b,hb⟩ := hv x
  let h := fun i => C c * b i - b k * r i
  let u := Function.update v k (combination v r)
  have hzero : h k = 0 := by simp [h, hr, mul_comm]
  refine ⟨fun i => h i + if i = k then b k else 0, ?_⟩
  have asis : combination u h = combination v h := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : i = k
    · subst i; simp [hzero]
    · simp [u, e]
  change combination u _ = _
  have extra : combination u (fun i => if i = k then b k else (0:ℤ[X])) =
      b k • combination v r := by
    simp [combination, ite_smul,u]
  calc
    _ = combination u h + combination u (fun i => if i = k then b k else (0:ℤ[X])) := by
      simp only [combination, add_smul, Finset.sum_add_distrib]
    _ = _ := by
      rw [asis, extra, show combination v h = C c • combination v b - b k • combination v r
        by unfold h; rw [subtract, scale, scale]]
      rw [sub_add_cancel, hb, map_mul, mul_smul]

theorem Full.replace [DecidableEq I] {v : I → W} (hv : Full v)
    (k : I) (r : I → ℤ[X]) {c : ℤ} (hc : c ≠ 0) (hr : r k = C c) :
    Full (Function.update v k (combination v r)) := by
  obtain ⟨N,hN,hn⟩ := hv
  exact ⟨_,mul_ne_zero hc hN,replace_span hn k r hr⟩

section Lattice
variable {K : Type}

def axes [DecidableEq K] (i : K) : K → ℤ[X] := fun j => if i = j then 1 else 0

theorem axes_full [DecidableEq I] : Full (axes (K := I)) := by
  refine ⟨1,by decide,fun x => ⟨x,?_⟩⟩
  funext i
  simp [combination, Finset.sum_apply, axes, mul_ite]

theorem Covers.residues {v : I → K → ℤ[X]} {N : ℤ} (hv : Covers N v) (hn : N ≠ 0)
    (t : ℤ) (x : K → ℤ) :
    ∃ (r : K → ℤ) (y : I → ℤ), (∀ k, 0 ≤ r k ∧ r k < |N|) ∧
      ∀ k, x k = r k + ∑ i, y i * eval t (v i k) := by
  obtain ⟨a,ha⟩ := hv (fun k => C (x k / N))
  refine ⟨fun k => x k % N,fun i => eval t (a i),
    fun k => ⟨Int.emod_nonneg _ hn,Int.emod_lt_abs _ hn⟩,fun k => ?_⟩
  have e := congrArg (eval t) (congrFun ha k)
  simp only [combination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    eval_finsetSum, eval_mul, eval_C] at e
  rw [e]
  exact (Int.emod_add_mul_ediv _ _).symm

end Lattice
end Squares.One
