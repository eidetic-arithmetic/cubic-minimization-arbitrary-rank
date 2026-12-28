import Squares.Classification

/-!
Integer prices and the level of least lattice slack. The latter is essential
when the inequality has integer points and its zero set has none.
-/
noncomputable section
namespace Squares.One.Guard
open Set
variable {I J : Type} [Fintype I]

theorem prices [Fintype J] (L : J → Price (I → ℚ)) :
    ∃ d : ℤ, 0 < d ∧ ∃ P : J → (I → ℤ) → ℤ,
      ∀ j z, (P j z : ℚ) = (d : ℚ)*L j (castGrid z) := by
  classical
  let e := Pi.basisFun ℚ I
  obtain ⟨d,hd,p,hp⟩ := common_denominator (fun ij : J × I => L ij.1 (e ij.2))
  refine ⟨d,by positivity,fun j z => ∑ i, z i * p (j,i),fun j z => ?_⟩
  have eq : ∑ i, (z i : ℚ) • e i = castGrid z := by
    simpa [e,castGrid] using (Pi.basisFun ℚ I).sum_repr (castGrid z)
  rw [← eq,map_sum,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (p (j,i) : ℚ) = d*L j (e i) := congrFun hp (j,i)
  rw [Int.cast_mul,he,map_smul,smul_eq_mul,Int.cast_natCast]
  ring

variable (Q : Guard I)

theorem denominator :
    ∃ d : ℚ, 0 < d ∧ ∀ z : I → ℤ, ∃ n : ℤ, d * Q.val (castGrid z) = n := by
  classical
  let e := Pi.basisFun ℚ I
  let L : Option I → Price (I → ℚ)
    | none => Q.b
    | some i => Q.A (e i)
  obtain ⟨k,hk,P,hP⟩ := prices L
  obtain ⟨r,hr,w,hw⟩ := common_denominator (fun _ : Unit => Q.c)
  have he : (w () : ℚ) = r*Q.c := congrFun hw ()
  refine ⟨(r : ℚ)*k,by positivity,fun z => ⟨r*((∑ i, z i * P (some i) z)+P none z)+k*w (),?_⟩⟩
  have sum : ∑ i, (z i : ℚ) • e i = castGrid z := by
    simpa [e,castGrid] using (Pi.basisFun ℚ I).sum_repr (castGrid z)
  have quad : (∑ i, ((z i * P (some i) z : ℤ) : ℚ)) =
      k*Q.A (castGrid z) (castGrid z) := by
    have eq : Q.A (castGrid z) = ∑ i, (z i : ℚ) • Q.A (e i) := by
      conv_lhs => rw [← sum]
      rw [map_sum]
      simp only [map_smul]
    rw [eq]
    rw [LinearMap.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_mul,hP,LinearMap.smul_apply,smul_eq_mul]
    simp only [L]
    ring
  rw [val,Int.cast_add,Int.cast_mul,Int.cast_add,Int.cast_sum,quad,hP,Int.cast_mul,he,
    Int.cast_natCast]
  simp only [L]
  ring

theorem top_level {bd : Bool} (hn : (Q.region bd).Nonempty) :
    ∃ o ∈ Q.region bd, (∀ z ∈ Q.region bd, Q.val (castGrid z) ≤ Q.val (castGrid o)) ∧
      ∀ z : I → ℤ, Q.val (castGrid z) = Q.val (castGrid o) → z ∈ Q.region bd := by
  obtain ⟨d,hd,hp⟩ := Q.denominator
  choose p he using hp
  let P := fun n : ℤ => ∃ z ∈ Q.region bd, -p z = n
  have low : ∃ b, ∀ n, P n → b ≤ n := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have le : Q.val (castGrid z) ≤ 0 := by
      cases bd
      · exact hz
      exact le_of_eq hz
    exact neg_nonneg.mpr (Int.cast_nonpos.mp (he z ▸ mul_nonpos_of_nonneg_of_nonpos hd.le le))
  obtain ⟨v,hv⟩ := hn
  obtain ⟨_,⟨o,ho,rfl⟩,hl⟩ := Int.exists_least_of_bdd (P := P) low ⟨_,v,hv,rfl⟩
  refine ⟨o,ho,fun z hz => ?_,fun z eq => ?_⟩
  · rw [← mul_le_mul_iff_right₀ hd,he,he,Int.cast_le]
    exact neg_le_neg_iff.mp (hl _ ⟨z,hz,rfl⟩)
  simpa only [region,mem_ofPred_eq,eq] using ho

end Squares.One.Guard
