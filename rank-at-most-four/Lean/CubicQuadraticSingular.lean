import CubicQuadraticPolar


namespace CubicQuadraticSingular
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets CubicQuadraticLift CubicQuadraticPolar
open CubicChartWitness
open scoped BigOperators
variable {n : ℕ}

def bil (f : Input n) (u v : V n) := ∑ i,u i*CubicMinorVertices.value (row f i) v

theorem bil_cons (a : ℤ) (m : Monomial n) (f : Input n) (u v : V n) :
    bil ((a,m)::f) u v=(a:ℝ)*(match m with | .quadratic j k => u j*v k+u k*v j | _ => 0)+bil f u v := by
  simp only [bil,row_cons,mul_add,Finset.sum_add_distrib]; congr 1
  cases m with
  | quadratic j k =>
    have term (i : Fin n) : u i*((a:ℝ)*CubicMinorVertices.value (rowTerm i (.quadratic j k)) v)=
        (if i=j then (a:ℝ)*u j*v k else 0)+(if i=k then (a:ℝ)*u k*v j else 0) := by
      rw [row_quadratic]; by_cases h : i=j <;> by_cases e : i=k <;>
        simp_all [unit,Ne.symm] <;> ring
    simp only [term,Finset.sum_add_distrib]; simp; ring
  | _ => simp [rowTerm,CubicMinorVertices.value]

theorem expansion (f : Input n) (q : IsQuadratic f) (u v : V n) (t : ℝ) :
    value f (fun i => u i+t*v i)=value f u+t*(value (part 1 f) v+bil f u v)+t^2*value (part 2 f) v := by
  induction f with
  | nil => simp [value,eval,sparse,part,bil,row,CubicMinorVertices.value]
  | cons a f ih =>
    have h := ih (fun b hb => q b (List.mem_cons_of_mem _ hb))
    have d := q a List.mem_cons_self
    rcases a with ⟨a,m⟩; rw [bil_cons,cons_value,cons_value,h]
    cases m <;> simp [deg] at d <;> simp [part,deg,cons_value,CubicShiftedJets.mon] <;> ring

theorem euler (f : Input n) (v : V n) : bil f v v=2*value (part 2 f) v := by
  induction f with
  | nil => simp [part,value,eval,sparse,bil,row,CubicMinorVertices.value]
  | cons t f ih =>
    rcases t with ⟨a,m⟩; rw [bil_cons,ih]; cases m <;> simp [part,deg,cons_value,CubicShiftedJets.mon] <;> ring

theorem diagonal (f : Input n) (v : V n) : HasDerivAt
    (fun t : ℝ => value (part 2 f) (fun k => v k+t)) (bil f 1 v) 0 := by
  induction f with
  | nil => simpa [part,value,eval,sparse,bil,row,CubicMinorVertices.value] using hasDerivAt_const (0:ℝ) (0:ℝ)
  | cons t f ih =>
    rcases t with ⟨a,m⟩; rw [bil_cons]
    cases m with
    | quadratic j k =>
      have d (i : Fin n) : HasDerivAt (fun t : ℝ => v i+t) 1 0 := by simpa using (hasDerivAt_const (0:ℝ) (v i)).add (hasDerivAt_id 0)
      have der := ((d j).mul (d k)).const_mul (a:ℝ)
      simp only [add_zero,one_mul,mul_one] at der
      simp only [part,List.filter_cons,deg,decide_true,if_true,cons_value,CubicShiftedJets.mon,Pi.one_apply,one_mul]
      convert der.add ih using 1 <;> first | rfl | ring
    | _ => simpa [part,deg] using ih

theorem derivative_lift (f : Input n) (q : IsQuadratic f) (v : V n) :
    value (inward (lift f)) v=n*value (part 2 f) v+total v*bil f 1 v := by
  have ft (t : ℝ) : total (fun i => v i+t)=total v+(n:ℝ)*t := by simp [total,Finset.sum_add_distrib]
  have deriv := ((hasDerivAt_const (0:ℝ) (total v)).add ((hasDerivAt_id 0).const_mul (n:ℝ))).mul (diagonal f v)
  have D := CubicShiftedJets.coordinate_derivative (lift f) v
  have eq : (fun t : ℝ => value (part 3 (lift f)) (fun i => v i+t))=
      fun t : ℝ => (total v+(n:ℝ)*t)*value (part 2 f) (fun i => v i+t) := by
    funext t; rw [(formulas f q _).2.1,ft]
  rw [eq] at D
  have h := D.unique deriv
  simpa [mul_comm] using h

/-- Every adverse direction of the lifted quadratic yields a small integral
kernel direction with nonpositive linear drift. -/
theorem direction (f : Input n) (q : IsQuadratic f) (S : ℕ) (size : CubicPolarChart.mass f≤(2:ℤ)^S)
    (cop : ∀ x : V n,(∀ i,0≤x i) → 0≤value (part 2 f) x) (v : V n) (shell : Shell v)
    (zero : value (part 3 (lift f)) v=0) (critical : value (inward (lift f)) v=0) (next : value (part 2 (lift f)) v≤0) :
    ∃ z : Point n,z≠0 ∧ (∀ i,0≤z i ∧ z i≤(2:ℤ)^(n.size*n+(4*n+2)*(S+1))) ∧
      (∀ i,∑ k,row f i k*z k=0) ∧ ∑ k,lin f k*z k≤0 := by
  obtain ⟨cube,j,vj⟩ := shell
  have pv : 0<total v := (by rw [vj]; norm_num : 0<v j).trans_le (Finset.single_le_sum (fun i _ => cube.1 i) (Finset.mem_univ j))
  rw [(formulas f q v).2.1] at zero
  have Q := (mul_eq_zero.mp zero).resolve_left pv.ne'
  rw [derivative_lift f q v,Q,mul_zero,zero_add] at critical
  have zB := (mul_eq_zero.mp critical).resolve_left pv.ne'
  rw [(formulas f q v).2.2,Q,zero_add] at next
  have L := nonpos_of_mul_nonpos_right next pv
  have rows : ∀ i,CubicMinorVertices.value (row f i) v=0 := by
    intro i; apply le_antisymm _ (row_nonnegative f v cube.1 cop Q i)
    have h := Finset.single_le_sum (s:=Finset.univ) (fun k _ => row_nonnegative f v cube.1 cop Q k) (Finset.mem_univ i)
    simpa [bil] using h.trans_eq (by simpa [bil] using zB)
  obtain ⟨z,p,b,k,l⟩ := CubicSmallCriticalKernel.small (row f) (lin f) j (S+1)
    (fun i k => (row_size f i k).trans (by rw [pow_succ]; linarith)) (fun i => (lin_size f i).trans (size.trans
      (pow_le_pow_right₀ (by decide) (by omega)))) v cube vj rows (by rwa [←linear])
  exact ⟨z,fun e => by subst z; simpa using p,b,k,l⟩

end CubicQuadraticSingular
