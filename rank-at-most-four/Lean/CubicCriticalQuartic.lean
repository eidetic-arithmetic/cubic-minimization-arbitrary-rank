import CubicFlatBoundaryProfile
import CubicLexRationalHeight

namespace CubicCriticalQuartic
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicMomentRows CubicQuadraticConstraints CubicPinnedQuartics CubicNegativeQuadraticHeight
variable {n : ℕ}

def normals (f : Input n) := [sparse (part 2 f),sparse (inward f)]
def core (f : Input n) := sparse (part 3 f)++squares (normals f)
def test (f : Input n) (j : Fin n) := pin (core f) j 1

theorem square_degree (f : Input n) : Quadratics (normals f) := by
  have both (t : ℤ × Monomial n) (h : t∈CubicFlatBoundaryProfile.normals f) : deg t.2=2 := by
    have hh : t∈part 2 (CubicFlatBoundaryProfile.normals f) := by rwa [CubicFlatBoundaryProfile.unit_degree]
    exact of_decide_eq_true (List.mem_filter.mp hh).2
  intro q h s hs; simp [normals] at h
  rcases h with rfl|rfl <;> obtain ⟨t,tm,rfl⟩ := List.mem_map.mp hs
  all_goals
    have d := both t (by first | exact List.mem_append_left _ tm | exact List.mem_append_right _ tm)
    change degree (exponent t.2)≤2
    rcases t with ⟨c,t⟩; cases t <;> simp [deg,exponent,degree_add,degree_axis] at d ⊢

theorem degree_bound (f : Input n) (j : Fin n) : Quartic (test f j) := by
  apply pin_degree; intro s hs
  rcases List.mem_append.mp hs with h|h
  · exact (sparse_degree _ _ h).trans (by decide)
  · exact squares_degree _ (square_degree f) _ h

theorem value_eq (f : Input n) (j : Fin n) (x : V n) :
    eval (test f j) x=value (part 3 f) x+(value (part 2 f) x)^2+(value (inward f) x)^2+(x j-1)^2 := by
  rw [test,pin_eval,core,show ∀ u v : Terms n,eval (u++v) x=eval u x+eval v x by intros; simp [eval],squares_eval]; simp [normals,value] <;> ring

theorem zero (f : Input n) (j : Fin n) (x : V n) (nn : 0≤value (part 3 f) x) :
    eval (test f j) x=0 ↔ value (part 3 f) x=0 ∧ value (inward f) x=0 ∧ value (part 2 f) x=0 ∧ x j=1 := by
  rw [value_eq]; constructor
  · intro h
    have q : (value (part 2 f) x)^2=0 := by nlinarith [sq_nonneg (x j-1),sq_nonneg (value (inward f) x),sq_nonneg (value (part 2 f) x)]
    have d : (value (inward f) x)^2=0 := by nlinarith [sq_nonneg (x j-1),sq_nonneg (value (inward f) x)]
    have e : (x j-1)^2=0 := by nlinarith [sq_nonneg (x j-1)]
    exact ⟨by linarith,pow_eq_zero d,pow_eq_zero q,sub_eq_zero.mp (pow_eq_zero e)⟩
  · rintro ⟨c,d,q,e⟩; simp [c,d,q,e]

theorem mass_bound (f : Input n) (j : Fin n) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S) :
    weight (test f j)≤(2:ℤ)^(2*S+8) := by
  have mass2 : CubicQuadraticConstraints.mass (normals f)≤4*(2:ℤ)^S := by
    simp [CubicQuadraticConstraints.mass,normals,weight_sparse]
    linarith only [m,mass_part 2 f,mass_inward f]
  have a := (squares_mass (normals f)).2.trans (pow_le_pow_left₀ (squares_mass _).1 mass2 2)
  have c : weight (core f)≤(2:ℤ)^(2*S+5) := by
    change weight (sparse (part 3 f)++_)≤_
    rw [show ∀ a b : Terms n,weight (a++b)=weight a+weight b by intros; simp [weight],weight_sparse,pow_add,Nat.mul_comm 2 S,pow_mul]
    have h := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=S)
    norm_num; nlinarith only [a,(mass_part 3 f).trans m,mul_le_mul_of_nonneg_right h (by positivity : 0≤(2:ℤ)^S)]
  exact pin_mass (core f) j 1 (2*S+5) 0 c (by decide) le_rfl (by norm_num)

end CubicCriticalQuartic
