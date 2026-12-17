import CubicRootSeparation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace CubicDeformedBox
open scoped BigOperators Topology
open Filter
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Exponent (n : ℕ) := Fin n → ℕ
abbrev Terms (n : ℕ) := List (ℤ × Exponent n)
variable {n : ℕ}

def degree (e : Exponent n) := ∑ j,e j
def power (e : Exponent n) (x : V n) := ∏ j,x j^e j
def eval (p : Terms n) (x : V n) := (p.map (fun t => (t.1:ℝ)*power t.2 x)).sum
def lower (e : Exponent n) (i : Fin n) := Function.update e i (e i-1)
def derivativeTerms (p : Terms n) (i : Fin n) : Terms n :=
  p.flatMap (fun t => if t.2 i=0 then [] else [(t.1*(t.2 i:ℤ),lower t.2 i)])

theorem degree_lower (e : Exponent n) (i : Fin n) (h : e i≠0) : degree (lower e i)+1=degree e := by
  have summ (k : Exponent n) := Finset.add_sum_erase Finset.univ (f:=k) (Finset.mem_univ i)
  have eq : ∑ j∈Finset.univ.erase i,lower e i j=∑ j∈Finset.univ.erase i,e j :=
    Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  unfold degree; rw [←summ (lower e i),←summ e,eq]; simp only [lower,Function.update_self]; omega

theorem partial_degree (p : Terms n) (i : Fin n) (h : ∀ t∈p,degree t.2≤3) :
    ∀ s∈derivativeTerms p i,degree s.2≤2 := by
  intro s hs; obtain ⟨t,ht,op⟩ := List.mem_flatMap.mp hs
  split at op
  · contradiction
  · obtain rfl := List.mem_singleton.mp op
    have e := degree_lower t.2 i ‹_›; have := h t ht; dsimp only; omega

private theorem factor (e : Exponent n) (x : V n) (i : Fin n) (t : ℝ) :
    power e (Function.update x i t)=t^(e i)*(∏ j∈Finset.univ.erase i,x j^e j) := by
  unfold power; rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]; congr 1
  exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

private theorem lower_value (e : Exponent n) (x : V n) (i : Fin n) :
    power (lower e i) x=(x i)^(e i-1)*(∏ j∈Finset.univ.erase i,x j^e j) := by
  unfold power; rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; simp only [lower,Function.update_self]
  congr 1
  exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

theorem slice_derivative (p : Terms n) (x : V n) (i : Fin n) :
    HasDerivAt (fun z => eval p (Function.update x i z)) (eval (derivativeTerms p i) x) (x i) := by
  induction p with
  | nil => simpa [eval,derivativeTerms] using (hasDerivAt_const (x:=x i) (c:=(0:ℝ)))
  | cons s p ih =>
    have m := ((hasDerivAt_pow (s.2 i) (x i)).mul_const (∏ j∈Finset.univ.erase i,x j^(s.2 j))).const_mul (s.1:ℝ)
    have all := m.add ih
    simp only [eval,List.map_cons,List.sum_cons,factor,derivativeTerms,List.flatMap_cons]
    by_cases z : s.2 i=0
    · simpa [z,eval,derivativeTerms,factor] using all
    · simpa [z,eval,derivativeTerms,lower_value,mul_assoc,factor] using all

theorem continuous_eval (p : Terms n) : Continuous (eval p) := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih =>
    have h : Continuous (fun x : V n => power t.2 x) := by unfold power; fun_prop
    exact (continuous_const.mul h).add ih

def box (n : ℕ) : Set (V n) := Set.Icc 0 1
def quartic (x : V n) := ∑ j,(x j)^4
noncomputable def cost (p : Terms n) (N : ℝ) (x : V n) := eval p x+quartic x/(4*N)
theorem quartic_range {x : V n} (hx : x∈box n) : 0≤quartic x ∧ quartic x≤n := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => by positivity
  · have b (i : Fin n) : (x i)^4≤(1:ℝ)^4 := pow_le_pow_left₀ (hx.1 i) (hx.2 i) _
    simpa [quartic] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => b i)

private theorem quartic_deriv (x : V n) (i : Fin n) :
    HasDerivAt (fun z => quartic (Function.update x i z)) (4*(x i)^3) (x i) := by
  have e (z : ℝ) : quartic (Function.update x i z)=z^4+∑ j∈Finset.univ.erase i,(x j)^4 := by
    unfold quartic; rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),Function.update_self]; congr 1
    exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  simp_rw [e]; simpa using (hasDerivAt_pow 4 (x i)).add_const (∑ j∈Finset.univ.erase i,(x j)^4)

theorem relations (p : Terms n) (N : ℝ) (pos : 0<N) (x : V n) (hx : x∈box n) (h : IsMinOn (cost p N) (box n) x)
    (i : Fin n) : (x i)^5=(x i)^4-N*(x i*(x i-1))*eval (derivativeTerms p i) x := by
  by_cases z : x i=0
  · simp [z]
  by_cases o : x i=1
  · simp [o]
  have xi : x i∈Set.Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne (hx.1 i) (Ne.symm z),lt_of_le_of_ne (hx.2 i) o⟩
  have min : IsLocalMin (fun t => cost p N (Function.update x i t)) (x i) := by
    apply Filter.mem_of_superset (Ioo_mem_nhds xi.1 xi.2)
    intro t ht
    have b : Function.update x i t∈box n := by
      constructor <;> intro j <;> by_cases q : j=i
      · subst j; simpa using ht.1.le
      · simpa [Function.update_of_ne q] using hx.1 j
      · subst j; simpa using ht.2.le
      · simpa [Function.update_of_ne q] using hx.2 j
    simpa using (h b : cost p N x≤cost p N (Function.update x i t))
  have der := (slice_derivative p x i).add ((quartic_deriv x i).div_const (4*N))
  have eq := der.deriv.symm.trans min.deriv_eq_zero
  field_simp [ne_of_gt pos] at eq
  linear_combination (x i*(x i-1)/4)*eq

/-- All facets are encoded in the same degree-five equations. The estimate
controls the original objective at the perturbed minimizer. -/
theorem approximation (p : Terms n) :
    ∃ a∈box n,IsMinOn (eval p) (box n) a ∧ ∀ N : ℝ,0<N →
      ∃ x∈box n, (∀ i,(x i)^5=(x i)^4-N*(x i*(x i-1))*eval (derivativeTerms p i) x) ∧
        eval p a≤eval p x ∧ eval p x≤eval p a+n/(4*N) := by
  have ne : (box n).Nonempty := ⟨0,by exact ⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨a,ha,ma⟩ := isCompact_Icc.exists_isMinOn ne (continuous_eval p).continuousOn
  refine ⟨a,ha,ma,?_⟩
  intro N hn
  have cc : Continuous (cost p N) := by
    have q : Continuous (@quartic n) := by unfold quartic; fun_prop
    exact (continuous_eval p).add (q.div_const _)
  obtain ⟨x,hx,mx⟩ := isCompact_Icc.exists_isMinOn ne cc.continuousOn
  refine ⟨x,hx,relations p N hn x hx mx,ma hx,?_⟩
  have best : cost p N x≤cost p N a := mx ha
  have qx := (quartic_range hx).1
  have qa := (quartic_range ha).2
  have den : 0<4*N := by positivity
  exact (le_add_of_nonneg_right (div_nonneg qx den.le)).trans (best.trans (add_le_add_left (div_le_div_of_nonneg_right qa den.le) _))

end CubicDeformedBox
