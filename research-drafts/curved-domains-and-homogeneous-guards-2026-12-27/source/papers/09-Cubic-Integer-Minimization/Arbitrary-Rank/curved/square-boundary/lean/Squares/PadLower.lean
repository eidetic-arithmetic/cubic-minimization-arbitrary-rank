import Squares.PadSection
import Squares.Escape
import Squares.Tall

/-! The degree obstruction for every polynomial section, independent of
the chosen circuit witness. -/
noncomputable section
namespace Squares.Pads
open Polynomial Filter
variable {d e : ℕ} {B : Circuit d e} {s K n : ℤ}

def reverseArgument : ℤ[X] →+* ℝ[X] :=
  (compRingHom (-X)).comp (mapRingHom (Int.castRingHom ℝ))

theorem degree_reverse (p : ℤ[X]) : (reverseArgument p).natDegree = p.natDegree := by
  change ((p.map (Int.castRingHom ℝ)).comp (-X)).natDegree = _
  rw [natDegree_comp,natDegree_neg,natDegree_X,mul_one]
  exact natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)) _

theorem reverse_X : reverseArgument X = -X := by
  change ((X : ℤ[X]).map (Int.castRingHom ℝ)).comp (-X) = _
  rw [map_X,X_comp]

theorem price_growth {z : Point d ℤ[X]} (hs : 0 < s) (h₁ : z.s.v (.data .one) = 1)
    (ht : Feasible z)
    (hv : scaled B (s : ℤ[X]) (K : ℤ[X]) (n : ℤ[X]) z = X) :
    (if s = 1 then 1 else 2) ≤ z.x.natDegree := by
  have lo (y : ℤ) : 0 ≤ y+s*eval y z.x := by
    let u := z.map (evalRingHom y)
    have hon : u.On false := (specialization z h₁ ht hv y).1
    have he : scaled B s K n u = y := (specialization z h₁ ht hv y).2
    have hx : (trim u).x = eval y z.x := rfl
    have h := mul_le_mul_of_nonneg_left (B.lower K n (show (trim u).On false from hon).2.1)
      (by omega : 0 ≤ s)
    rw [hx] at h
    rw [scaled] at he
    have hp : 0 ≤ padCost u.pad := sumSq_nonneg _
    linarith only [he,h,hp]
  by_contra! he
  have small : z.x.natDegree < 2 := by split at he <;> omega
  obtain ⟨a,b,hx⟩ := exists_eq_X_add_C_of_natDegree_le_one (show z.x.natDegree ≤ 1 by omega)
  have hz : (((1+s*a : ℤ)) : ℚ) = 0 := by
    apply One.affine_nonneg (c := ((s*b : ℤ) : ℚ))
    intro y
    have h := lo y
    rw [hx,eval_add,eval_mul,eval_C,eval_X,eval_C] at h
    have h' : 0 ≤ (1+s*a)*y+s*b := by linarith only [h]
    exact_mod_cast h'
  have eq := Int.cast_eq_zero.mp hz
  have dv : s ∣ 1 := ⟨-a,by linarith⟩
  have one := Int.eq_one_of_dvd_one hs.le dv
  rw [ite_eq_left one] at he
  have hc := eq_C_of_natDegree_eq_zero (by omega : z.x.natDegree = 0)
  have eq0 := congrArg (eval (0 : ℤ)) hx
  have eq1 := congrArg (eval (1 : ℤ)) hx
  have ex : eval (0 : ℤ) z.x = eval (1 : ℤ) z.x := by rw [hc,eval_C,eval_C]
  simp only [eval_add,eval_mul,eval_C,eval_X,mul_zero,mul_one] at eq0 eq1
  rw [one,one_mul] at eq
  omega

theorem real_degree {z : Point d ℤ[X]} (hs : 0 < s) (hd : 2 ≤ d) (hK : 1 ≤ K)
    (h₁ : z.s.v (.data .one) = 1) (ht : Feasible z)
    (hv : scaled B (s : ℤ[X]) (K : ℤ[X]) (n : ℤ[X]) z = X) :
    (z.s.w (pos none 0)).natDegree = 3*d*z.x.natDegree := by
  let p := (trim z).map reverseArgument
  have hp : p.s.v (.data .one) = 1 := by
    change reverseArgument (z.s.v _) = 1
    rw [h₁,map_one]
  have feasible (k : ℕ) : (sample p k).x^2 + (sample p k).m^2 ≤ (sample p k).t := by
    let f := (atNat k).comp reverseArgument
    change (f z.x)^2 + (f z.m)^2 ≤ f z.t
    have he (a : ℤ[X]) : f a = ((eval (-(k:ℤ)) a : ℤ) : ℝ) := by
      change eval (k:ℝ) ((a.map (Int.castRingHom ℝ)).comp (-X)) = _
      rw [eval_comp,eval_neg,eval_X,eval_map]
      simpa using (eval₂_hom (p := a) (Int.castRingHom ℝ) (-(k:ℤ)))
    rw [he,he,he]
    exact_mod_cast ht (-(k:ℤ))
  have esc : Tendsto (fun k => B.cubic (K : ℝ) (n : ℝ) (sample p k)) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (-(s:ℝ)*b)]
      with k hk
    let f := (atNat k).comp reverseArgument
    have h := congrArg f hv
    rw [map_scaled,map_intCast,map_intCast,map_intCast,scaled] at h
    have he : f X = -(k:ℝ) := by simp [f,reverse_X,atNat]
    rw [he] at h
    have ht' : trim (z.map f) = sample p k := by
      simp [trim,sample,p,Point.map,Table.map,f,Function.comp_def]
    rw [ht'] at h
    have hb : 0 ≤ padCost (z.map f).pad := sumSq_nonneg _
    apply (mul_le_mul_iff_right₀ hs').mp
    linarith only [h,hb,hk]
  have h := (degree_rigidity (by omega : 1 ≤ d) (by exact_mod_cast hK : (1:ℝ) ≤ K)
    hp (Eventually.of_forall feasible) esc).2.2
  exact (degree_reverse _).symm.trans (h.trans (by rw [show p.x = reverseArgument z.x from rfl,
    degree_reverse]))

end Squares.Pads
