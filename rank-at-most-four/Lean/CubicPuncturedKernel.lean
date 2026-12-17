import CubicShortKernel
namespace CubicPuncturedKernel
open CubicShortKernel
variable {n : ℕ} {ι : Type*}

private theorem cross (r : Fin n → ℤ) (c d : ℤ) (x y : Fin n → ℤ) :
    pair r (fun i => c*x i-d*y i)=c*pair r x-d*pair r y := by
  simp [pair,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm]

theorem short (rows : ι → Fin n → ℤ) (q : Fin n → ℤ) (T : ℕ) (mass : ∀ i j,|rows i j|≤(2:ℤ)^T)
    (full : ∀ x : Fin n → ℤ,(∀ i,pair (rows i) x=0) → pair q x=0 → x=0)
    (k : Fin n) (u : Fin n → ℤ) (pos : 0<u k) (ker : ∀ i,pair (rows i) u=0) :
    ∃ s : Fin n → ℤ,0<s k ∧ (∀ i,|s i|≤(2:ℤ)^(width n*(T+1))) ∧ ∀ i,s i*u k=u i*s k := by
  have un : u≠0 := fun e => (ne_of_gt pos) (congrFun e k)
  obtain ⟨v,vn,kv,vB⟩ := bounded rows T mass ⟨u,un,ker⟩
  let a := pair q u
  let b := pair q v
  have an : a≠0 := fun h => un (full u ker h)
  have bn : b≠0 := fun h => vn (full v kv h)
  let z (i : Fin n) := a*v i-b*u i
  have zero : z=0 := full z (fun i => by dsimp only [z]; rw [cross,kv,ker]; ring)
    (by dsimp only [z]; rw [cross]; dsimp only [a,b]; ring)
  have e (i) : a*v i=b*u i := sub_eq_zero.mp (congrFun zero i)
  have non : v k≠0 := by intro o; exact (mul_ne_zero bn pos.ne') ((e k).symm.trans (by rw [o,mul_zero]))
  have prop (i) : v i*u k=u i*v k := by
    apply mul_left_cancel₀ an
    calc a*(v i*u k) = (b*u i)*u k := by rw [←mul_assoc,e]
         _ = u i*(b*u k) := by ring
         _ = a*(u i*v k) := by rw [←e k]; ring
  by_cases p : 0<v k
  · exact ⟨v,p,vB,prop⟩
  · refine ⟨-v,(by change 0 < -v k; omega),fun i => by simpa using vB i,fun i => ?_⟩
    change -v i*u k=u i*(-v k); rw [neg_mul,mul_neg,prop]
end CubicPuncturedKernel
