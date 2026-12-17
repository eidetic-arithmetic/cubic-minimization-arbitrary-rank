import CubicQuadraticConstraints
import CubicPolarChart

namespace CubicCompactInequality
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicMomentRows CubicIntegralChart
open CubicQuadraticConstraints CubicComponentHeight
open scoped BigOperators
variable {n : ℕ}

abbrev Label (n : ℕ) := Fin n ⊕ ((Fin n × Fin n) ⊕ Unit)
abbrev dim (n : ℕ) := Fintype.card (Label n)
noncomputable def ix (t : Label n) : Fin (dim n) := Fintype.equivFin _ t
def base (i : Fin n) : Label n := .inl i
def pair (i j : Fin n) : Label n := .inr (.inl (i,j))
def slack (n : ℕ) : Label n := .inr (.inr ())
noncomputable def variableExp (t : Label n) := axis (ix t) 1

noncomputable def liftExp : Monomial n → Exponent (dim n)
  | .constant => 0
  | .linear i => variableExp (base i)
  | .quadratic i j => variableExp (base i)+variableExp (base j)
  | .cubic i j k => variableExp (pair i j)+variableExp (base k)

noncomputable def lifted (f : Input n) : Terms (dim n) := f.map (fun t => (t.1,liftExp t.2))
noncomputable def productRow (i j : Fin n) : Terms (dim n) :=
  [(1,variableExp (pair i j)),(-1,variableExp (base i)+variableExp (base j))]
noncomputable def faceRow (j : Fin n) : Terms (dim n) := [(1,variableExp (base j)),(-1,0)]
noncomputable def thresholdRow (f : Input n) : Terms (dim n) :=
  (CubicPolarChart.mass f+1,variableExp (slack n))::lifted f
noncomputable def constraints (f : Input n) (j : Fin n) : List (Terms (dim n)) :=
  thresholdRow f::faceRow j::(Finset.univ : Finset (Fin n × Fin n)).toList.map (fun p => productRow p.1 p.2)

noncomputable def project (v : V (dim n)) : V n := fun i => v (ix (base i))
def value (f : Input n) (x : V n) := eval (sparse f) x
private theorem zeroDegree : degree (0 : Exponent n)=0 := by simp [degree]
private theorem zeroPower (x : V n) : power 0 x=1 := by simp [power]
private theorem variable_power (t : Label n) (x : V (dim n)) : power (variableExp t) x=x (ix t) := by simp [variableExp,power_axis]
private theorem variable_degree (t : Label n) : degree (variableExp t)=1 := degree_axis _ _
theorem quadratic (f : Input n) (j : Fin n) : Quadratics (constraints f j) := by
  have lifts (t : Monomial n) : degree (liftExp t)≤2 := by cases t <;> simp [liftExp,degree_add,variable_degree,zeroDegree]
  intro q hq t ht
  rcases List.mem_cons.mp hq with rfl|hq
  · rcases List.mem_cons.mp ht with rfl|ht
    · simp [variable_degree]
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht; exact lifts s.2
  · rcases List.mem_cons.mp hq with rfl|hq
    · simp only [faceRow,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl <;> simp [variable_degree,zeroDegree]
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
      simp only [productRow,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl <;> simp [variable_degree,degree_add]

theorem lifted_eval (f : Input n) (v : V (dim n))
    (mul : ∀ i j,v (ix (pair i j))=project v i*project v j) : eval (lifted f) v=value f (project v) := by
  have mon (t : Monomial n) : power (liftExp t) v=power (exponent t) (project v) := by
    cases t <;> simp [liftExp,exponent,power_add,power_axis,variable_power,zeroPower,mul,project]
  simp [eval,lifted,value,sparse,List.map_map,Function.comp_def,mon]
theorem equation_spec (f : Input n) (j : Fin n) (v : V (dim n)) :
    (∀ q∈constraints f j,eval q v=0) ↔
      (∀ i k,v (ix (pair i k))=project v i*project v k) ∧ project v j=1 ∧
      ((CubicPolarChart.mass f:ℝ)+1)*v (ix (slack n))+value f (project v)=0 := by
  have prod (i k) : eval (productRow i k) v=v (ix (pair i k))-project v i*project v k := by simp [eval,productRow,variable_power,power_add,project]; ring
  have face : eval (faceRow j) v=project v j-1 := by simp [eval,faceRow,variable_power,zeroPower,project]; ring
  have thresh : eval (thresholdRow f) v=((CubicPolarChart.mass f:ℝ)+1)*v (ix (slack n))+eval (lifted f) v := by simp [thresholdRow,eval,variable_power]
  simp only [constraints,List.mem_cons,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
  constructor
  · intro h
    have M (i k) := sub_eq_zero.mp ((prod i k).symm.trans (h _ (Or.inr (Or.inr ⟨(i,k),rfl⟩))))
    exact ⟨M,sub_eq_zero.mp (face.symm.trans (h _ (Or.inr (Or.inl rfl)))),by rw [←lifted_eval f v M,←thresh]; exact h _ (Or.inl rfl)⟩
  · rintro ⟨M,F,T⟩ q (rfl|rfl|⟨⟨i,k⟩,rfl⟩)
    · rw [thresh,lifted_eval f v M,T]
    · rw [face,F,sub_self]
    · rw [prod,M,sub_self]

noncomputable def extend (x : V n) (b : ℝ) (k : Fin (dim n)) : ℝ :=
  match (Fintype.equivFin (Label n)).symm k with
  | .inl i => x i
  | .inr (.inl (i,j)) => x i*x j
  | .inr (.inr _) => b

theorem value_bound (f : Input n) (x : V n) (hx : x∈box n) : |value f x|≤(CubicPolarChart.mass f:ℝ) := by
  have b (e : Exponent n) : |power e x|≤1 := by
    simp only [power,Finset.abs_prod,abs_pow]
    apply Finset.prod_le_one (fun _ _ => by positivity)
    intro i _; apply pow_le_one₀ (abs_nonneg _); rw [abs_of_nonneg (hx.1 i)]; exact hx.2 i
  change |score (sparse f) (fun e => power e x)|≤_
  simpa [sparse,weight,CubicPolarChart.mass,List.map_map,Function.comp_def] using score_bound (sparse f) _ 1 (fun t _ => b t.2)

theorem image (f : Input n) (j : Fin n) (x : V n) :
    (∃ v∈feasible (constraints f j),project v=x) ↔ x∈box n ∧ x j=1 ∧ value f x≤0 := by
  have M : (0:ℝ)≤CubicPolarChart.mass f := by exact_mod_cast CubicPolarChart.mass_nonneg f
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨_,fj,eq⟩ := (equation_spec f j v).mp h.2
    exact ⟨⟨fun i => h.1.1 _,fun i => h.1.2 _⟩,fj,by linarith only [eq,mul_nonneg (by linarith : 0≤(CubicPolarChart.mass f:ℝ)+1) (h.1.1 (ix (slack n)) : 0≤v _) ]⟩
  · rintro ⟨hx,fj,low⟩
    let A := (CubicPolarChart.mass f:ℝ)+1
    have pos : 0 < A := by dsimp [A]; linarith
    let b := -value f x/A
    have b0 : 0≤b := div_nonneg (neg_nonneg.mpr low) pos.le
    have b1 : b≤1 := by apply (div_le_one pos).mpr; dsimp [A]; linarith [(abs_le.mp (value_bound f x hx)).1]
    let v := extend x b
    have pr : project v=x := by funext i; simp [project,v,extend,ix,base]
    refine ⟨v,⟨?_,(equation_spec f j v).mpr ⟨?_,pr ▸ fj,?_⟩⟩,pr⟩
    · have bounds (k : Fin (dim n)) : 0≤v k ∧ v k≤1 := by
        unfold v extend
        split
        · exact ⟨hx.1 _,hx.2 _⟩
        · exact ⟨mul_nonneg (hx.1 _) (hx.1 _),mul_le_one₀ (hx.2 _) (hx.1 _) (hx.2 _)⟩
        · exact ⟨b0,b1⟩
      exact ⟨fun i => (bounds i).1,fun i => (bounds i).2⟩
    · intro i k; simp [v,extend,ix,pair,pr]
    · rw [pr]; change A*extend x b (ix (slack n))+value f x=0
      simp [extend,ix,slack,b,mul_div_cancel₀ _ pos.ne']

theorem mass_eq (f : Input n) (j : Fin n) :
    CubicQuadraticConstraints.mass (constraints f j)=2*CubicPolarChart.mass f+3+2*(n:ℤ)^2 := by
  have m := CubicPolarChart.mass_nonneg f
  have lift : weight (lifted f)=CubicPolarChart.mass f := by simp [lifted,CubicPolarChart.mass,weight,List.map_map,Function.comp_def]
  have p (t : Fin n × Fin n) : weight (productRow t.1 t.2)=2 := by simp [productRow,weight]
  have len : (Finset.univ : Finset (Fin n × Fin n)).toList.length=n*n := by simp
  simp only [CubicQuadraticConstraints.mass,constraints,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,p,
    Finset.length_toList,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  change |CubicPolarChart.mass f+1|+weight (lifted f)+(weight (faceRow j)+_) = _
  rw [abs_of_nonneg (by omega),lift]; simp [weight,faceRow,List.map_const',List.sum_replicate,len]; ring

def cap (n : ℕ) (M : ℤ) := CubicPencilHeight.cap (CubicQuarticPenalty.I (dim n)) (8+8*(2*M+3+2*(n:ℤ)^2)^2)

theorem positive_coordinate (f : Input n) (j k : Fin n) (x : V n)
    (sep : ∃ r : ℝ,0 < r ∧ ∀ v∈box n,v j=1 → value f v≤0 → 0 < v k → r≤v k)
    (hx : x∈box n) (one : x j=1) (ok : value f x≤0) (pos : 0 < x k) :
    1/((cap n (CubicPolarChart.mass f):ℝ)+1) < x k := by
  obtain ⟨v,hv,e⟩ := (image f j x).mpr ⟨hx,one,ok⟩
  obtain ⟨r,rp,all⟩ := sep
  have agree (u : V (dim n)) : u (ix (base k))=project u k := rfl
  have separated : ∃ r : ℝ,0 < r ∧ ∀ u∈feasible (constraints f j),0 < u (ix (base k)) → r≤u (ix (base k)) := by
    refine ⟨r,rp,?_⟩; intro u hu up
    obtain ⟨ub,uj,good⟩ := (image f j (project u)).mp ⟨u,hu,rfl⟩
    exact all _ ub uj good up
  have vp : 0 < v (ix (base k)) := by rw [agree v,e]; exact pos
  have g := coordinate_floor (constraints f j) (quadratic f j) (ix (base k)) separated v hv vp
  rw [agree v,e] at g
  have C : CubicQuadraticConstraints.bound (coordinate (ix (base k))) (constraints f j)=cap n (CubicPolarChart.mass f) := by
    simp [CubicQuadraticConstraints.bound,cap,coordinate,weight,mass_eq]
  rwa [C] at g

end CubicCompactInequality
