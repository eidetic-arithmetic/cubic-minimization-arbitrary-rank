import CubicBinaryFace
import CubicExactCriticalChart

namespace CubicFlatBoundaryProfile
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicQuadraticLift CubicChartWitness CubicBinaryFace
variable {n : ℕ}

def normals (f : Input n) := part 2 f++inward f
def test (s : Fin n → Option (Fin 2)) (f : Input n) := lift (restrict s (normals f))

theorem unit_degree (f : Input n) : part 2 (normals f)=normals f := by
  have ok (t : ℤ × Monomial n) (ht : t∈normals f) : deg t.2=2 := by
    rcases List.mem_append.mp ht with q|q
    · exact of_decide_eq_true (List.mem_filter.mp q).2
    · obtain ⟨⟨a,m⟩,_,mem⟩ := List.mem_flatMap.mp q
      cases m <;> simp [inwardTerm] at mem
      rcases mem with rfl|rfl|rfl <;> rfl
  exact List.filter_eq_self.mpr (fun t ht => decide_eq_true (ok _ ht))

theorem identity (s : Fin n → Option (Fin 2)) (f : Input n) (x : V 2) :
    value (part 3 (test s f)) x=total x*(value (part 2 f) (embed s x)+value (inward f) (embed s x)) := by
  let a := restrict s (normals f)
  have eq : part 2 a=a := (parts ..).trans (congrArg (restrict s) (unit_degree f))
  have low : IsQuadratic a := fun t ht => by
    have h : t∈part 2 a := by rw [eq]; exact ht
    exact (of_decide_eq_true (List.mem_filter.mp h).2).le
  rw [test,(formulas a low x).2.1,eq,value_eq,normals,app_value]

theorem mass_bound (s : Fin n → Option (Fin 2)) (f : Input n) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S) :
    CubicPolarChart.mass (test s f)≤(2:ℤ)^(S+4) := by
  have ab (a b : Input n) : CubicPolarChart.mass (a++b)=CubicPolarChart.mass a+CubicPolarChart.mass b := by simp [CubicPolarChart.mass]
  have p := CubicBinaryFace.mass s (normals f)
  rw [normals,ab] at p
  rw [test,CubicQuadraticLift.mass,pow_add]; norm_num; unfold normals
  linarith only [p,m,mass_inward f,mass_part 2 f,show 0≤(2:ℤ)^S by positivity]

theorem nonnegative (s : Fin n → Option (Fin 2)) (f : Input n)
    (zero : ∀ x : V 2,value (part 3 f) (embed s x)=0)
    (cop : ∀ u : V n,(∀ i,0≤u i) → 0≤value (part 3 f) u)
    (q : ∀ u∈box n,value (part 3 f) u=0 → 0≤value (part 2 f) u) :
    ∀ x : V 2,(∀ i,0≤x i) → 0≤value (part 3 (test s f)) x := by
  apply CubicRawSingularThreshold.copositive
  intro x hx; rw [←CubicRawSingularThreshold.leading]
  change 0≤value (part 3 (test s f)) x; rw [identity]
  have cb := cube s x hx
  exact mul_nonneg (Finset.sum_nonneg (fun i _ => hx.1 i))
    (add_nonneg (q _ cb (zero x)) (inward_nonneg f _ cb.1 (zero x) cop))

theorem ones_zero (s : Fin n → Option (Fin 2)) (f : Input n)
    (zero : ∀ x : V 2,value (part 3 f) (embed s x)=0)
    (cop : ∀ u : V n,(∀ i,0≤u i) → 0≤value (part 3 f) u)
    (q : ∀ u∈box n,value (part 3 f) u=0 → 0≤value (part 2 f) u)
    (gone : ¬BinaryCriticalRays.Nonzero (CubicBinaryProfile.profile (test s f))) :
    value (inward f) (embed s (1 : V 2))=0 ∧ value (part 2 f) (embed s (1 : V 2))=0 := by
  have hit := (CubicBinaryProfile.form_eq (test s f) (1:V 2)).trans (CubicBinaryProfile.zero_form _ gone ..)
  rw [identity,show total (1:V 2)=2 by simp [total]] at hit
  have cb := cube s (1:V 2) (by constructor <;> intro i <;> simp)
  have a := q _ cb (zero 1)
  have b := inward_nonneg f _ cb.1 (zero 1) cop
  constructor <;> linarith only [hit,a,b]

end CubicFlatBoundaryProfile
