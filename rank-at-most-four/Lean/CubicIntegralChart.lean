import CubicChartWitness
import CubicRawRayWitness

namespace CubicIntegralChart
open CubicDeformedBox CubicMomentRows CubicChartWitness CubicPolyhedra CubicIntegerJets
open IntegerMonoidCover CubicOrthantReduction CubicCellBitBounds CubicRawWitnessBudget CubicRawRayWitness
open scoped BigOperators
variable {n : ℕ}

def input (c : Cell n) (f : Input n) : Input c.rays.length :=
  (pullback c (objective f)).map (fun u => (u.1.num,u.2))

private theorem pullback_integral (c : Cell n) (f : Input n) :
    ∀ u∈pullback c (objective f),∃ z : ℤ,u.1=(z:ℚ) := by
  have fac (i) : ∀ v∈factors c i,∃ z : ℤ,v.1=(z:ℚ) := by
    intro v hv; rcases List.mem_cons.mp hv with rfl|hm
    · exact ⟨_,rfl⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm; exact ⟨_,rfl⟩
  have one : ∀ v∈unitFactor c.rays.length,∃ z : ℤ,v.1=(z:ℚ) := by
    intro v hv; obtain rfl := List.mem_singleton.mp hv; exact ⟨1,by simp⟩
  have expand (g : ℤ) (a b d : List (Factor c.rays.length)) (ha : ∀ v∈a,∃ z : ℤ,v.1=(z:ℚ))
      (hb : ∀ v∈b,∃ z : ℤ,v.1=(z:ℚ)) (hd : ∀ v∈d,∃ z : ℤ,v.1=(z:ℚ)) :
      ∀ v∈expand3 (g:ℚ) a b d,∃ z : ℤ,v.1=(z:ℚ) := by
    intro v hv; obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp hv
    obtain ⟨j,hj,m⟩ := List.mem_flatMap.mp m; obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,ea⟩ := ha i hi; obtain ⟨b,eb⟩ := hb j hj; obtain ⟨d,ed⟩ := hd k hk
    exact ⟨g*a*b*d,by simp [ea,eb,ed]⟩
  intro u hu; obtain ⟨t,ht,e⟩ := List.mem_flatMap.mp hu
  obtain ⟨⟨g,s⟩,_,rfl⟩ := List.mem_map.mp ht
  cases s with
  | constant => obtain rfl := List.mem_singleton.mp e; exact ⟨g,rfl⟩
  | linear i => exact expand _ _ _ _ (fac i) one one u e
  | quadratic i j => exact expand _ _ _ _ (fac i) (fac j) one u e
  | cubic i j k => exact expand _ _ _ _ (fac i) (fac j) (fac k) u e

theorem represent (c : Cell n) (f : Input n) : objective (input c f)=pullback c (objective f) := by
  simp only [objective,input,List.map_map]
  apply List.map_congr_left (g:=fun u => u) _ |>.trans (List.map_id _)
  intro u hu; obtain ⟨z,eq⟩ := pullback_integral c f u hu
  exact Prod.ext (by simp [Function.comp_def,eq]) rfl

private theorem length_expand {r} (g : ℚ) (a b d : List (Factor r)) : (expand3 g a b d).length=a.length*b.length*d.length := by
  simp [expand3,List.length_flatMap,List.map_map,Function.comp_def,Nat.mul_assoc]
theorem length_bound (c : Cell n) (f : Input n) : (input c f).length≤f.length*(c.rays.length+1)^3 := by
  have bound (t : ℚ × Monomial n) : (expandTerm c t.1 t.2).length≤(c.rays.length+1)^3 := by
    cases t.2 <;> simp [expandTerm,length_expand,factors,unitFactor] <;> nlinarith [Nat.zero_le c.rays.length,(Nat.zero_le (c.rays.length^2)),Nat.zero_le (c.rays.length^3)]
  simp only [input,List.length_map,pullback,objective,List.flatMap_map]
  induction f with
  | nil => simp
  | cons s f ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    have := bound ((s.1:ℚ),s.2); dsimp [Function.comp_def] at *; omega

theorem coefficient_bound (c : Cell n) (f : Input n) (S W : ℕ) (size : ∀ t∈f,|t.1|≤(2:ℤ)^S)
    (a : ∀ i,|c.anchor i|≤(2:ℤ)^W) (v : ∀ j i,|(c.rays.get j) i|≤(2:ℤ)^W) :
    ∀ t∈input c f,|t.1|≤(2:ℤ)^(S+3*W) := by
  have bd := pullback_coeff c (objective f) ((2:ℚ)^S) ((2:ℚ)^W) (by positivity) (one_le_pow₀ (by decide))
    (by intro t ht; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht; change |(s.1:ℚ)|≤(2:ℚ)^S; exact_mod_cast size s hs)
    (fun i => by exact_mod_cast a i) (fun j i => by exact_mod_cast v j i)
  intro t ht; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨z,eq⟩ := pullback_integral c f u hu
  have h := bd u hu
  rw [eq,←pow_mul,Nat.mul_comm W 3,←pow_add] at h
  simp only [eq,Rat.num_intCast]; exact_mod_cast h

def exponent : Monomial n → Exponent n
  | .constant => 0 | .linear i => axis i 1 | .quadratic i j => axis i 1+axis j 1
  | .cubic i j k => axis i 1+axis j 1+axis k 1
def sparse (f : Input n) : Terms n := f.map fun t => (t.1,exponent t.2)
def high (f : Input n) : Terms n := (sparse f).filter (fun t => degree t.2=3)
def low (f : Input n) : Terms n := (sparse f).filter (fun t => degree t.2≠3)
theorem degrees (f : Input n) : (∀ s∈high f,degree s.2=3) ∧ (∀ s∈low f,degree s.2≤2) := by
  constructor
  · intro s hs; exact of_decide_eq_true (List.mem_filter.mp hs).2
  · intro s hs; obtain ⟨sm,ne⟩ := List.mem_filter.mp hs
    obtain ⟨⟨z,t⟩,ht,rfl⟩ := List.mem_map.mp sm; cases t <;> simp_all only [exponent,degree_add,degree_axis,decide_eq_true_eq,Nat.reduceAdd,ne_eq] <;> first | contradiction | decide | simp [degree]

theorem split_eval (f : Input n) (z : Point n) :
    eval (high f) (fun i => (z i:ℝ))+eval (low f) (fun i => (z i:ℝ))=(evalZ f z:ℝ) := by
  induction f with
  | nil => simp [high,low,sparse,eval,evalZ]
  | cons t f ih =>
    have mon (m : Monomial n) : power (exponent m) (fun i => (z i:ℝ))=(CubicIntegerJets.mon z m:ℝ) := by
      cases m <;> simp only [exponent,power_add,power_axis,CubicIntegerJets.mon,pow_one,Int.cast_one,Int.cast_mul] <;> simp [power]
    by_cases h : degree (exponent t.2)=3 <;>
      simp [high,low,sparse,h,eval,evalZ,mon,List.filter_cons] at * <;> linarith only [ih]

theorem mass (f : Input n) (B : ℤ) (hn : 0≤B) (hb : ∀ t∈f,|t.1|≤B) :
    weight (high f)≤f.length*B ∧ weight (low f)≤f.length*B := by
  induction f with
  | nil => simp [high,low,sparse,weight]
  | cons t f ih =>
    obtain ⟨a,b⟩ := ih (fun s hs => hb s (List.mem_cons_of_mem _ hs))
    have w := hb t List.mem_cons_self
    by_cases h : degree (exponent t.2)=3 <;> simp [high,low,sparse,weight,h,List.filter_cons,add_mul] at * <;> omega

end CubicIntegralChart
