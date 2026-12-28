import Squares.Coordinates
import Squares.Budget
import Mathlib.Analysis.Polynomial.Basic

/-! Necessity of degree 3d over the reals. Only eventual feasibility
at natural arguments and escape along those arguments are assumed. -/

noncomputable section
namespace Squares
open Polynomial Filter

variable {d e : ℕ}

def atNat (k : ℕ) : ℝ[X] →+* ℝ := evalRingHom (k : ℝ)
def sample (z : Point d ℝ[X]) (k : ℕ) := z.map (atNat k)

theorem degree_small {x p : ℝ[X]} (hx : 0 < x.natDegree)
    (hb : ∀ᶠ k in atTop, (atNat k p)^2 ≤ atNat k x) : p.natDegree < x.natDegree := by
  by_contra! hp
  have lt : x.natDegree < (p^2).natDegree := by rw [natDegree_pow]; omega
  have lead : 0 ≤ (p^2-x).leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree lt), leadingCoeff_pow]
    exact sq_nonneg _
  have dg : 0 < (p^2-x).degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_sub_eq_left_of_natDegree_lt lt]
    omega
  have tend : Tendsto (fun k : ℕ => atNat k (p^2-x)) atTop atTop :=
    (tendsto_atTop_of_leadingCoeff_nonneg dg lead).comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hk'⟩ := (hb.and (tend.eventually_gt_atTop 0)).exists
  rw [map_sub, map_pow] at hk'
  exact (sub_pos.mp hk').not_ge hk

private theorem err_add {a b : ℝ[X]} {N : ℕ} (ha : a.natDegree < N)
    (hb : b.natDegree < N) : (a+b).natDegree < N :=
  (natDegree_add_le _ _).trans_lt (max_lt ha hb)

private theorem dom_eq {a b : ℝ[X]} (h : (a-b).natDegree < b.natDegree) :
    a.natDegree = b.natDegree := by
  simpa using natDegree_add_eq_right_of_natDegree_lt h

private theorem big_product {x u v : ℝ[X]} (hx : 0 < x.natDegree) (hu : u ≠ 0)
    (h : (v-x*u).natDegree < x.natDegree) :
    v.natDegree = x.natDegree + u.natDegree ∧ v ≠ 0 := by
  have eq := natDegree_mul (ne_zero_of_natDegree_gt hx) hu
  have lt : (v-x*u).natDegree < (x*u).natDegree := by omega
  have hv := (dom_eq lt).trans eq
  exact ⟨hv, ne_zero_of_natDegree_gt (show 0 < v.natDegree by omega)⟩

theorem degree_rigidity {C : Circuit d e} {n K : ℝ} {z : Point d ℝ[X]}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (h1 : z.s.v (.data .one) = 1)
    (feas : ∀ᶠ k in atTop, (sample z k).x^2 + (sample z k).m^2 ≤ (sample z k).t)
    (esc : Tendsto (fun k => C.cubic K n (sample z k)) atTop atBot) :
    0 < z.x.natDegree ∧
    z.m.natDegree = d*z.x.natDegree ∧
    (z.s.w (pos none 0)).natDegree = 3*d*z.x.natDegree := by
  have hx : 0 < z.x.natDegree := by
    by_contra! hzero
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hzero)
    obtain ⟨k,hf,hk⟩ := (feas.and (esc.eventually_lt_atBot (-(z.x.coeff 0)))).exists
    have hl := C.lower K n hf
    have hval : (sample z k).x = z.x.coeff 0 := by
      change eval (k:ℝ) z.x = _
      conv_lhs => rw [he, eval_C]
    rw [hval] at hl
    exact hk.not_ge hl
  have he : ∀ᶠ k in atTop, C.energy n (sample z k) ≤ atNat k z.x := by
    filter_upwards [feas, esc.eventually_lt_atBot 0] with k hf hk
    change _ ≤ (sample z k).x
    exact (C.energy_le n hf hK).trans (by linarith only [hk])
  have rep (i : Report d e) : (C.report z.s i).natDegree < z.x.natDegree := by
    apply degree_small hx
    filter_upwards [feas, he] with k hf hk
    rw [map_report]
    exact (C.report_le n hf i).trans hk
  have Pu (i : Slot d) : (z.s.u i - z.x * z.s.v i).natDegree < z.x.natDegree := by
    apply degree_small hx
    filter_upwards [feas, he] with k hf hk
    rw [map_sub, map_mul]
    exact (C.controls n hf i).u.trans hk
  have Pp (i : Slot d) : (z.s.p i - z.m * z.s.v i).natDegree < z.x.natDegree := by
    apply degree_small hx
    filter_upwards [feas, he] with k hf hk
    rw [map_sub, map_mul]
    exact (C.controls n hf i).p.trans hk
  have Pw (i : Slot d) : (z.s.w i - z.m * z.s.p i).natDegree < z.x.natDegree := by
    apply degree_small hx
    filter_upwards [feas, he] with k hf hk
    rw [map_sub, map_mul]
    exact (C.controls n hf i).w.trans hk
  have stepH (j : Fin d) :
      (z.h none j.val - z.x*z.h none (j.val+1)).natDegree < z.x.natDegree := by
    have h := err_add (err_add (rep (.step none j)) (Pu (pos none (j.val+1))))
      (rep (.small (.digit j)))
    have ee : z.h none j.val - z.x*z.h none (j.val+1) =
        C.report z.s (.step none j) + (z.s.u (pos none (j.val+1)) -
        z.x*z.s.v (pos none (j.val+1))) + C.report z.s (.small (.digit j)) := by
      simp only [Point.h, pos_fin, Circuit.report, step, cell, small]
      ring
    rw [ee]
    exact h
  have dh (k : ℕ) (hk : k ≤ d) :
      (z.h none k).natDegree = (d-k)*z.x.natDegree ∧ z.h none k ≠ 0 := by
    induction hk using Nat.decreasingInduction with
    | self => simp [Point.h, top, h1]
    | of_succ k hk ih =>
      have h := big_product hx ih.2 (stepH ⟨k,hk⟩)
      refine ⟨h.1.trans ?_,h.2⟩
      rw [ih.1, show d-k = d-(k+1)+1 by omega, Nat.add_mul, one_mul, add_comm]
  have hy := dh 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at hy
  have xle : z.x.natDegree ≤ (z.h none 0).natDegree := by
    rw [hy.1]
    exact Nat.le_mul_of_pos_left _ hd
  have hdiff := err_add (rep (.last none)) (Pp (.data .one))
  have hM : (z.h none 0 - z.m).natDegree < z.x.natDegree := by
    simpa only [Circuit.report, top, h1, mul_one, sub_add_sub_cancel, Point.h] using hdiff
  have hm : z.m.natDegree = d*z.x.natDegree := by
    rw [← hy.1]
    apply dom_eq
    rw [← natDegree_neg, neg_sub]
    exact hM.trans_le xle
  have hxM : z.x.natDegree ≤ z.m.natDegree := by omega
  have hpm := big_product (hx.trans_le hxM) hy.2 ((Pp (pos none 0)).trans_le hxM)
  have hw := big_product (hx.trans_le hxM) hpm.2 ((Pw (pos none 0)).trans_le hxM)
  refine ⟨hx,hm,?_⟩
  rw [hw.1, hpm.1, hm, ← hy.1]
  rw [hy.1]
  ring

theorem escape_degree {C : Circuit d e} {n K : ℝ} (a : Coord d → ℝ[X])
    (hd : 2 ≤ d) (hK : 1 ≤ K)
    (feas : ∀ᶠ k in atTop, (atNat k (a .x))^2 + (atNat k (a .m))^2 ≤ atNat k (a .t))
    (esc : Tendsto (fun k => C.cubic K n (sample (unpack a) k)) atTop atBot) :
    3*d ≤ (a (.w (pos none 0))).natDegree := by
  obtain ⟨h,_,eq⟩ := degree_rigidity (by omega : 1 ≤ d) hK (unpack_one a) feas esc
  exact (Nat.le_mul_of_pos_right _ h).trans_eq eq.symm

end Squares
