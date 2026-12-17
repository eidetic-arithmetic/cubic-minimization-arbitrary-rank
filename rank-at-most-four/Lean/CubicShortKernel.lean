import Mathlib.Algebra.Order.Ring.Abs
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An integer kernel vector with explicit coefficient bounds, independently of the number of rows. -/
namespace CubicShortKernel
variable {ι : Type*}

def pair {n : ℕ} (a b : Fin n → ℤ) := ∑ i,a i*b i
def minor {n : ℕ} (p r : Fin (n+1) → ℤ) (j : Fin n) := p 0*r j.succ-r 0*p j.succ
def tail {n : ℕ} (v : Fin (n+1) → ℤ) (i : Fin n) := v i.succ
def lift {n : ℕ} (p : Fin (n+1) → ℤ) (y : Fin n → ℤ) : Fin (n+1) → ℤ :=
  Fin.cons (-pair (tail p) y) (fun j => p 0*y j)

theorem eliminate {n : ℕ} (p r x : Fin (n+1) → ℤ) :
    pair (minor p r) (tail x)=p 0*pair r x-r 0*pair p x := by
  simp only [pair,minor,tail,Fin.sum_univ_succ (f:=fun i => r i*x i),Fin.sum_univ_succ (f:=fun i => p i*x i),
    sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum]; ring

theorem rebuild {n : ℕ} (p r : Fin (n+1) → ℤ) (y : Fin n → ℤ) :
    pair r (lift p y)=pair (minor p r) y := by
  have shuffle (j : Fin n) : r j.succ*(p 0*y j)=p 0*(r j.succ*y j) := by ring
  rw [pair,Fin.sum_univ_succ]; simp only [pair,lift,Fin.cons_zero,Fin.cons_succ,
    tail,minor,sub_mul,mul_assoc,Finset.sum_sub_distrib,shuffle,←Finset.mul_sum,mul_neg]; ring

def width : ℕ → ℕ
  | 0 => 1 | n+1 => 2*width n+n+3

theorem bounded {n : ℕ} (R : ι → Fin n → ℤ) (S : ℕ) (H : ∀ i j,|R i j|≤(2:ℤ)^S)
    (h : ∃ x : Fin n → ℤ,x≠0 ∧ ∀ i,pair (R i) x=0) :
    ∃ z : Fin n → ℤ,z≠0 ∧ (∀ i,pair (R i) z=0) ∧ ∀ j,|z j|≤(2:ℤ)^(width n*(S+1)) := by
  classical
  induction n generalizing S with
  | zero =>
    obtain ⟨x,hx,_⟩ := h; exact False.elim (hx (Subsingleton.elim ..))
  | succ n ih =>
    by_cases has : ∃ p,R p 0≠0
    · obtain ⟨p,hp⟩ := has
      obtain ⟨x,hx,kx⟩ := h
      have sub : tail x≠0 := by
        intro eq
        have he (j : Fin n) : x j.succ=0 := congrFun eq j
        have hh := kx p
        simp only [pair,Fin.sum_univ_succ,he,mul_zero,Finset.sum_const_zero,add_zero] at hh
        have hz := (mul_eq_zero.mp hh).resolve_left hp
        exact hx (funext (Fin.cases hz he))
      have bound (i j) : |minor (R p) (R i) j|≤(2:ℤ)^(2*S+1) := by
        have b (k l : ι) (a b : Fin (n+1)) : |R k a*R l b|≤(2:ℤ)^S*2^S := by
          rw [abs_mul]; exact mul_le_mul (H ..) (H ..) (abs_nonneg _) (by positivity)
        have w := (abs_sub (R p 0*R i j.succ) (R i 0*R p j.succ)).trans (add_le_add (b ..) (b ..))
        rw [show 2*S+1=S+S+1 by omega,pow_succ,pow_add]; exact w.trans_eq (by ring)
      obtain ⟨y,ny,ky,by'⟩ := ih (fun i => minor (R p) (R i)) (2*S+1) bound
        ⟨tail x,sub,fun i => by rw [eliminate,kx,kx]; ring⟩
      refine ⟨lift (R p) y,?_,fun i => (rebuild ..).trans (ky i),?_⟩
      · intro eq; apply ny; ext j
        exact (mul_eq_zero.mp (show R p 0*y j=0 from congrFun eq j.succ)).resolve_left hp
      · let E := width n*(2*S+1+1)
        let U : ℤ := 2^S*2^E
        have prod (k : Fin (n+1)) (j : Fin n) : |R p k*y j|≤U := by
          rw [abs_mul]; exact mul_le_mul (H ..) (by' _) (abs_nonneg _) (by positivity)
        have htot : |pair (tail (R p)) y|≤(n:ℤ)*U := by
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => prod j.succ j))
        have pow : (n:ℤ)+1≤(2:ℤ)^(n+1) := by exact_mod_cast (Nat.lt_two_pow_self (n:=n+1)).le
        have hb : ((n:ℤ)+1)*U≤(2:ℤ)^(width (n+1)*(S+1)) := by
          have h' := mul_le_mul_of_nonneg_right pow (show 0≤U by dsimp [U]; positivity)
          refine h'.trans ?_; dsimp [U]; rw [←pow_add,←pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          dsimp [E,width]; nlinarith only [Nat.zero_le (n*S),Nat.zero_le S]
        have up : (0:ℤ)≤U := by dsimp [U]; positivity
        intro j; refine Fin.cases ?_ (fun k => ?_) j
        · change |-pair (tail (R p)) y|≤_; rw [abs_neg]; exact htot.trans ((by nlinarith : (n:ℤ)*U≤(n+1)*U).trans hb)
        · exact (prod 0 k).trans ((by nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℤ)) up] : U≤(n+1)*U).trans hb)
    · push_neg at has
      refine ⟨Fin.cons 1 (fun _ => 0),fun eq => (by have h := congrFun eq 0; change (1:ℤ)=0 at h; contradiction : False),?_,?_⟩
      · intro i; simp [pair,Fin.sum_univ_succ,has]
      · intro j; refine Fin.cases ?_ (fun k => ?_) j
        · exact one_le_pow₀ (by decide)
        · change |(0:ℤ)|≤_; simp

theorem four_five : width 4=72 ∧ width 5=151 := by decide
end CubicShortKernel

open Lean Elab Command in
run_cmd do
  let claims := [`CubicShortKernel.eliminate,`CubicShortKernel.rebuild,`CubicShortKernel.bounded,`CubicShortKernel.four_five]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
