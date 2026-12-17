import CubicShiftedJets

namespace CubicQuadraticLift
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open scoped BigOperators
variable {n : ℕ}

def IsQuadratic (f : Input n) := ∀ t∈f,deg t.2≤2

def raise (j : Fin n) : Monomial n → Monomial n
  | .constant => .linear j | .linear i => .quadratic j i | .quadratic i k => .cubic j i k
  | .cubic i k h => .cubic i k h

def times (j : Fin n) (f : Input n) := f.map (fun t => (t.1,raise j t.2))
def extend (f : Input n) : List (Fin n) → Input n
  | [] => f
  | j::js => times j f++extend f js
def lift (f : Input n) := extend f (List.finRange n)
def total (x : V n) := ∑ i,x i

theorem part_app (d : ℕ) (f g : Input n) : part d (f++g)=part d f++part d g := by simp [part]
theorem zero_high (f : Input n) (q : IsQuadratic f) : part 3 f=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro t h; simp only [decide_eq_true_eq]; have := q t h; omega

theorem times_value (j : Fin n) (f : Input n) (q : IsQuadratic f) (x : V n) :
    value (times j f) x=x j*value f x ∧
    value (part 3 (times j f)) x=x j*value (part 2 f) x ∧
    value (part 2 (times j f)) x=x j*value (part 1 f) x := by
  induction f with
  | nil => simp [part,times,value,eval,sparse]
  | cons t f ih =>
    have h := ih (fun b hb => q b (List.mem_cons_of_mem _ hb))
    have term := q t List.mem_cons_self
    rcases t with ⟨a,m⟩
    cases m <;> simp [deg] at term <;>
      simp [times,part,deg,raise,cons_value,CubicShiftedJets.mon,List.filter_cons] at h ⊢ <;> simp [h.1,h.2.1,h.2.2] <;> (repeat' apply And.intro) <;> ring

theorem formulas (f : Input n) (q : IsQuadratic f) (x : V n) :
    value (lift f) x=(1+total x)*value f x ∧
    value (part 3 (lift f)) x=total x*value (part 2 f) x ∧
    value (part 2 (lift f)) x=value (part 2 f) x+total x*value (part 1 f) x := by
  have aux (js : List (Fin n)) :
      value (extend f js) x=(1+(js.map x).sum)*value f x ∧
      value (part 3 (extend f js)) x=(js.map x).sum*value (part 2 f) x ∧
      value (part 2 (extend f js)) x=value (part 2 f) x+(js.map x).sum*value (part 1 f) x := by
    induction js with
    | nil => simp [extend,zero_high f q,show value ([] : Input n) x=0 from rfl]
    | cons j js ih =>
      simp only [extend,part_app,app_value,List.map_cons,List.sum_cons,(times_value j f q x).1,(times_value j f q x).2.1,
        (times_value j f q x).2.2,ih.1,ih.2.1,ih.2.2]
      constructor; · ring
      constructor <;> ring
  simpa [lift,total,List.finRange, List.map_ofFn,Fin.sum_ofFn] using aux (List.finRange n)

theorem mass (f : Input n) : CubicPolarChart.mass (lift f)=(n+1:ℤ)*CubicPolarChart.mass f := by
  have tm (j : Fin n) : CubicPolarChart.mass (times j f)=CubicPolarChart.mass f := by
    simp [times,CubicPolarChart.mass,List.map_map,Function.comp_def]
  have h (js : List (Fin n)) : CubicPolarChart.mass (extend f js)=(js.length+1:ℤ)*CubicPolarChart.mass f := by
    induction js with
    | nil => simp [extend]
    | cons j js ih =>
      have ap (a b : Input n) : CubicPolarChart.mass (a++b)=CubicPolarChart.mass a+CubicPolarChart.mass b := by simp [CubicPolarChart.mass]
      rw [extend,ap] 
      rw [tm,ih]; simp; ring
  simpa [lift] using h (List.finRange n)

end CubicQuadraticLift
