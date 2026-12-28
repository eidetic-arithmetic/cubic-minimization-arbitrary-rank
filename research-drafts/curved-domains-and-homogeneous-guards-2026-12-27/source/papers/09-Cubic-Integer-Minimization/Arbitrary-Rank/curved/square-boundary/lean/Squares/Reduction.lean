import Squares.Frame

/-!
Reduction by minimizing the sum of the column weights. This proof needs no
limiting matrix. In the application the weight is the squared-length degree
plus one, with zero assigned to an identically null column.
-/
noncomputable section
namespace Squares.One
open Polynomial
variable {I W : Type} [AddCommGroup W] [Module ℤ[X] W]

structure Size (W : Type) [AddCommGroup W] [Module ℤ[X] W] where
  h : W → ℕ
  zero : h 0 = 0
  scale : ∀ (a : ℤ[X]) (w : W), a ≠ 0 →
    h (a • w) = if h w = 0 then 0 else h w + 2*a.natDegree
  add : ∀ u v, h (u+v) ≤ max (h u) (h v)

namespace Size
variable (H : Size W)

theorem drop (a : ℤ[X]) (w : W) (ha : 0 < H.h (a • w)) :
    H.h ((a - C a.leadingCoeff * X^a.natDegree) • w) < H.h (a • w) := by
  have an : a ≠ 0 := by rintro rfl; simp [H.zero] at ha
  have e := H.scale a w an
  have hw : H.h w ≠ 0 := by intro h; rw [e,ite_eq_left h] at ha; omega
  have t : (a - C a.leadingCoeff * X^a.natDegree).degree < a.degree :=
    degree_sub_lt_left (by rw [degree_C_mul_X_pow _ (leadingCoeff_ne_zero.mpr an),
      degree_eq_natDegree an]) an (leadingCoeff_C_mul_X_pow _ _).symm
  by_cases hz : a - C a.leadingCoeff * X^a.natDegree = 0
  · rwa [hz,zero_smul,H.zero]
  have lower := natDegree_lt_natDegree hz t
  rw [H.scale _ _ hz, e, ite_eq_right hw, ite_eq_right hw]
  omega

theorem sum_small {m : ℕ} (hm : 0 < m) (f : I → W) (s : Finset I)
    (h : ∀ i, H.h (f i) < m) : H.h (∑ i ∈ s, f i) < m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [H.zero] using hm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (H.add _ _).trans_lt (max_lt (h i) ih)

theorem sub_small {m : ℕ} {x y : W} (hx : H.h x < m) (hy : H.h y < m) :
    H.h (x-y) < m := by
  have he : H.h (-y) = H.h y := by
    by_cases h : H.h y = 0 <;> simpa [h] using H.scale (-1) y (by simp)
  rw [sub_eq_add_neg]
  exact (H.add _ _).trans_lt (max_lt hx (by rwa [he]))

variable [Fintype I]

def Reduced (v : I → W) :=
  ∀ (a : I → ℤ[X]) (i : I), H.h (a i • v i) ≤ H.h (combination v a)

/-- A failure of the predictable-degree rule yields an integer monomial
relation. Its pivot coefficient is a NONZERO CONSTANT. -/
theorem descent {v : I → W} (bad : ¬ H.Reduced v) :
    ∃ (k : I) (r : I → ℤ[X]) (c : ℤ), c ≠ 0 ∧ r k = C c ∧
      H.h (combination v r) < H.h (v k) := by
  classical
  unfold Reduced at bad
  push Not at bad
  obtain ⟨a,j,hj⟩ := bad
  let f := fun i => H.h (a i • v i)
  obtain ⟨top,_,maxi⟩ := Finset.univ.exists_max_image f ⟨j, Finset.mem_univ _⟩
  let m := f top
  have below : H.h (combination v a) < m :=
    hj.trans_le (maxi j (Finset.mem_univ _))
  have pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) below
  let S := Finset.univ.filter (fun i => f i = m)
  have mem (i : I) : i ∈ S ↔ f i = m := by simp [S]
  obtain ⟨k,hk,least⟩ := S.exists_min_image (fun i => (a i).natDegree)
    ⟨top,(mem top).mpr rfl⟩
  have ek := (mem k).mp hk
  have ak : a k ≠ 0 := by
    intro h
    have : H.h (a k • v k) = m := ek
    rw [h,zero_smul,H.zero] at this
    omega
  let e := (a k).natDegree
  let r : I → ℤ[X] := fun i =>
    if i ∈ S then C (a i).leadingCoeff * X^((a i).natDegree-e) else 0
  have rk : r k = C (a k).leadingCoeff := by simp [r,hk,e]
  let lead := fun i => X^e * r i
  have rest (i : I) : H.h ((a i - lead i) • v i) < m := by
    by_cases hi : i ∈ S
    · have he : e ≤ (a i).natDegree := least i hi
      have eq : lead i = C (a i).leadingCoeff * X^(a i).natDegree := by
        simp only [lead,r,ite_eq_left hi]
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le he]
      have full : H.h (a i • v i) = m := (mem i).mp hi
      rw [eq, ← full]
      exact H.drop _ _ (by omega)
    · have hne := mt (mem i).mpr hi
      simp only [lead,r,ite_eq_right hi,mul_zero,sub_zero]
      exact lt_of_le_of_ne (maxi i (Finset.mem_univ _)) hne
  have low : H.h (combination v lead) < m := by
    have hrest := H.sum_small pos (fun i => (a i-lead i) • v i) Finset.univ rest
    change H.h (combination v (fun i => a i - lead i)) < m at hrest
    rw [subtract] at hrest
    simpa using H.sub_small below hrest
  refine ⟨k,r,_,leadingCoeff_ne_zero.mpr ak,rk,?_⟩
  have pivot : H.h (a k • v k) = m := ek
  rw [H.scale _ _ ak] at pivot
  have hv : H.h (v k) ≠ 0 := by intro he; rw [ite_eq_left he] at pivot; omega
  rw [ite_eq_right hv] at pivot
  unfold lead at low
  rw [One.scale, H.scale _ _ (by simp), natDegree_X_pow] at low
  unfold e at low
  split at low <;> omega

theorem exists_reduced (v : I → W) (hv : Full v) :
    ∃ w : I → W, Full w ∧ H.Reduced w ∧ ∀ i, H.h (w i) ≤ H.h (v i) := by
  classical
  let good := fun t : ℕ => ∃ w : I → W, Full w ∧ (∀ i, H.h (w i) ≤ H.h (v i)) ∧
    ∑ i, H.h (w i) = t
  have start : ∃ t, good t := ⟨_,v,hv,fun _ => le_rfl,rfl⟩
  obtain ⟨w,hw,bnd,hw'⟩ := Nat.find_spec start
  refine ⟨w,hw,?_,bnd⟩
  by_contra bad
  obtain ⟨k,r,c,hc,hr,lower⟩ := H.descent bad
  let z := Function.update w k (combination w r)
  have step (i) : H.h (z i) ≤ H.h (w i) := by
    by_cases he : i = k
    · subst i; simpa [z] using lower.le
    · simp [z,he]
  have strict : ∑ i, H.h (z i) < ∑ i, H.h (w i) :=
    Finset.sum_lt_sum (fun i _ => step i) ⟨k,Finset.mem_univ _,by simpa [z] using lower⟩
  rw [hw'] at strict
  exact strict.not_ge (Nat.find_min' start
    ⟨z, hw.replace k r hc hr, fun i => (step i).trans (bnd i),rfl⟩)

end Size
end Squares.One
