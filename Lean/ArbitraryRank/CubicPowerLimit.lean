import CubicPowerRow
import CubicGlobal

/-! Strict signs on the highest group imply the original signs at
any sufficiently advanced point of the approximating tail. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.PowerRow
open scoped Classical
variable {ι : Type} [Fintype ι] (r : PowerRow ι)
  {x v z : Space ι} {t : ℝ*} {i : r.I}

theorem limit_term (hi : i ∈ r.highest v) (hv : StdV v)
    (ht : Huge t) (hz : NearV (z-t • v) x) (j : r.I) :
    Near (r.term z j * exponential (-(t * r.l i v)))
      (if j ∈ r.highest v then r.term x j else 0) := by
  have h₁ := (r.int j).rat.std.eval hz
  rw [map_sub,map_smul,smul_eq_mul] at h₁
  rw [term,term,mul_assoc,← exponential_add,← sub_eq_add_neg]
  split
  next hj =>
    have he := le_antisymm (r.highest_iff.mp hi j) (r.highest_iff.mp hj i)
    rw [← he]
    exact (r.alg j).std.near.mul h₁.exponential
  next hj =>
    have he : r.l j v < r.l i v := by
      refine (r.highest_iff.mp hi j).lt_of_ne fun h => hj ?_
      rw [r.highest_iff,h]
      exact r.highest_iff.mp hi
    have hd := ht.mul_std (((r.int i).rat.std hv).sub ((r.int j).rat.std hv)) (sub_pos.mpr he)
    have hh : Huge (-(r.l j z - t * r.l i v)) := by
      rw [show -(r.l j z - t * r.l i v) =
        t * (r.l i v - r.l j v) - (r.l j z - t * r.l j v) by ring]
      exact hd.sub h₁.lim
    exact Near.mul_zero (r.alg j).std.lim (negative_exponential hh)

theorem limit_eval (hi : i ∈ r.highest v) (hv : StdV v) (ht : Huge t)
    (hz : NearV (z-t • v) x) :
    Near (r.eval z * exponential (-(t * r.l i v))) ((r.leading v).eval x) := by
  rw [r.leading_eval,eval,Finset.sum_mul]
  have h := Near.sum (s := Finset.univ) (fun j _ => r.limit_term hi hv ht hz j)
  simpa only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] using h

theorem lift (hn : Nonempty r.I) (hv : StdV v) (ht : Huge t) (hz : NearV (z-t • v) x)
    (hp : 0 < (r.leading v).eval x) : 0 < r.eval z := by
  obtain ⟨i,hi⟩ := r.top_exists hn v
  exact pos_of_mul_pos_left ((r.limit_eval hi hv ht hz).pos hp) (exponential_pos _).le

#print axioms lift
end CubicMin.PowerRow
