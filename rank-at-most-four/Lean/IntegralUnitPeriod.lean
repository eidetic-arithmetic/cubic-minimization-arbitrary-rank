import Mathlib

/-! A computable positive power of an integral unimodular matrix fixes any
specified affine lattice coset modulo a scalar denominator. -/
namespace IntegralUnitPeriod
open Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev Vec (n : ℕ) := Fin n → ℤ

def fixes {n : ℕ} (M : Mat n) (D : ℕ) (c : Vec n) (m : ℕ) :=
  ∀ i,(D:ℤ) ∣ (M^m).mulVec c i-c i

instance {n : ℕ} (M : Mat n) (D : ℕ) (c : Vec n) (m : ℕ) : Decidable (fixes M D c m) :=
  inferInstanceAs (Decidable (∀ i,(D:ℤ) ∣ (M^m).mulVec c i-c i))

theorem exists_period {n : ℕ} (U : (Mat n)ˣ) (D : ℕ) (hD : 0<D) (c : Vec n) :
    ∃ m : ℕ,0 < m ∧ fixes (U:Mat n) D c m := by
  letI : NeZero D := ⟨Nat.ne_of_gt hD⟩
  let φ : Mat n →+* Matrix (Fin n) (Fin n) (ZMod D) := (Int.castRingHom (ZMod D)).mapMatrix
  let V := Units.map φ.toMonoidHom U
  let m := orderOf V
  refine ⟨m,orderOf_pos V,?_⟩
  have hm : φ ((U:Mat n)^m)=1 := by
    simpa [V,m,map_pow] using congrArg (fun g : (Matrix (Fin n) (Fin n) (ZMod D))ˣ => (g : Matrix (Fin n) (Fin n) (ZMod D)))
      (pow_orderOf_eq_one V)
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).1
  rw [Int.cast_sub,sub_eq_zero]
  have hg : (Int.castRingHom (ZMod D)) (((U:Mat n)^m).mulVec c i) =
      (φ ((U:Mat n)^m)).mulVec (fun j => (c j:ZMod D)) i := by
    simp [φ,Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply]
  change (Int.castRingHom (ZMod D)) _ = _
  rw [hg,hm,Matrix.one_mulVec]

def period {n : ℕ} (U : (Mat n)ˣ) (D : ℕ) (hD : 0<D) (c : Vec n) :=
  Nat.find (exists_period U D hD c)

theorem period_spec {n : ℕ} (U : (Mat n)ˣ) (D : ℕ) (hD : 0<D) (c : Vec n) :
    0<period U D hD c ∧ fixes (U:Mat n) D c (period U D hD c) := Nat.find_spec (exists_period U D hD c)

def offset {n : ℕ} (M : Mat n) (c : Vec n) (D : ℕ) : Vec n :=
  fun i => (M.mulVec c i-c i)/(D:ℤ)

theorem affine_coset {n : ℕ} (M : Mat n) (c x : Vec n) (D : ℕ) (h : ∀ i,(D:ℤ) ∣ M.mulVec c i-c i) :
    (fun i => (D:ℤ)*(offset M c D i+M.mulVec x i)+c i)= M.mulVec (fun i => (D:ℤ)*x i+c i) := by
  funext i
  have he := Int.ediv_mul_cancel (h i)
  simp only [Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib,offset] at he ⊢
  rw [mul_comm (D:ℤ) ((_-_)/_),he]
  have ht : (∑ j,M i j*((D:ℤ)*x j))=(D:ℤ)*∑ j,M i j*x j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  linarith

end IntegralUnitPeriod
