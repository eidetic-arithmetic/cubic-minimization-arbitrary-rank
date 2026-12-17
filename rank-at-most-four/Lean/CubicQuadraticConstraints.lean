import CubicQuarticPenalty
import CubicComponentHeight

namespace CubicQuadraticConstraints
open CubicDeformedBox CubicMomentRows CubicPenaltyLimit
open scoped BigOperators
variable {n : ℕ}

def multiply (p q : Terms n) : Terms n := p.flatMap fun s => q.map fun t => (s.1*t.1,s.2+t.2)
def squares (qs : List (Terms n)) : Terms n := qs.flatMap fun q => multiply q q
def mass (qs : List (Terms n)) : ℤ := (qs.map weight).sum
def Quadratics (qs : List (Terms n)) := ∀ q∈qs,∀ t∈q,degree t.2≤2

theorem multiply_eval (p q : Terms n) (v : V n) : eval (multiply p q) v=eval p v*eval q v := by
  have elem (s : ℤ × Exponent n) : eval (q.map fun t => (s.1*t.1,s.2+t.2)) v=((s.1:ℝ)*power s.2 v)*eval q v := by
    induction q with
    | nil => simp [eval]
    | cons t q ih =>
      simp only [List.map_cons,eval,List.sum_cons,Int.cast_mul,power_add] at *
      rw [ih]; ring
  induction p with
  | nil => simp [multiply,eval]
  | cons s p ih =>
    have ap (a b : Terms n) : eval (a++b) v=eval a v+eval b v := by simp [eval]
    change eval (_++multiply p q) v=((s.1:ℝ)*power s.2 v+eval p v)*eval q v
    rw [ap,elem,ih]; ring

theorem multiply_mass (p q : Terms n) : weight (multiply p q)=weight p*weight q := by
  have elem (s : ℤ × Exponent n) : weight (q.map fun t => (s.1*t.1,s.2+t.2))=|s.1| *weight q := by
    induction q with
    | nil => simp [weight]
    | cons t q ih => simp only [List.map_cons,weight,List.sum_cons,abs_mul] at *; rw [ih]; ring
  induction p with
  | nil => simp [multiply,weight]
  | cons s p ih =>
    have ap (a b : Terms n) : weight (a++b)=weight a+weight b := by simp [weight]
    change weight (_++multiply p q)=(|s.1|+weight p)*weight q
    rw [ap,elem,ih]; ring

theorem squares_degree (qs : List (Terms n)) (h : Quadratics qs) : ∀ t∈squares qs,degree t.2≤4 := by
  intro t ht; obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp ht
  change t∈multiply q q at hm; unfold multiply at hm
  obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hm
  change t∈q.map (fun w => (u.1*w.1,u.2+w.2)) at hv
  obtain ⟨v,hmv,rfl⟩ := List.mem_map.mp hv
  exact (degree_add u.2 v.2).trans_le (Nat.add_le_add (h q hq u hu) (h q hq v hmv))

theorem squares_eval (qs : List (Terms n)) (x : V n) :
    eval (squares qs) x=(qs.map fun q => (eval q x)^2).sum := by
  induction qs with
  | nil => simp [squares,eval]
  | cons q qs ih =>
    have ap (a b : Terms n) : eval (a++b) x=eval a x+eval b x := by simp [eval]
    change eval (multiply q q++squares qs) x=(eval q x)^2+(qs.map fun r => (eval r x)^2).sum
    rw [ap,multiply_eval,ih,pow_two]

theorem squares_zero (qs : List (Terms n)) (x : V n) :
    0≤eval (squares qs) x ∧ (eval (squares qs) x=0 ↔ ∀ q∈qs,eval q x=0) := by
  induction qs with
  | nil => simp [squares,eval]
  | cons q qs ih =>
    have sum : eval (squares (q::qs)) x=(eval q x)^2+eval (squares qs) x := by simp [squares_eval]
    rw [sum]; refine ⟨add_nonneg (sq_nonneg _) ih.1,?_⟩
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) ih.1,ih.2]
    simp

theorem squares_mass (qs : List (Terms n)) : 0≤mass qs ∧ weight (squares qs)≤(mass qs)^2 := by
  induction qs with
  | nil => simp [squares,mass,weight]
  | cons q qs ih =>
    have ap (a b : Terms n) : weight (a++b)=weight a+weight b := by simp [weight]
    change 0≤weight q+mass qs ∧ weight (multiply q q++squares qs)≤(weight q+mass qs)^2
    rw [ap,multiply_mass]
    exact ⟨add_nonneg (weight_nonneg _) ih.1,by nlinarith only [ih.2,mul_nonneg (weight_nonneg q) ih.1]⟩

def bound (g : Terms n) (qs : List (Terms n)) :=
  CubicPencilHeight.cap (CubicQuarticPenalty.I n) (2+6*weight g+8*(mass qs)^2)
def feasible (qs : List (Terms n)) := {v : V n | v∈box n ∧ ∀ q∈qs,eval q v=0}

theorem component_gap (g : Terms n) (qs : List (Terms n)) (dg : ∀ t∈g,degree t.2≤3) (dq : Quadratics qs)
    (K : Set (V n)) (closed : IsClosed K) (a : V n) (ha : a∈feasible qs ∩ K)
    (away : ∀ x∈feasible qs ∩ K,x∈interior K) (best : IsMinOn (eval g) (feasible qs ∩ K) a) (nz : eval g a≠0) :
    1/((bound g qs:ℝ)+1) < |eval g a| := by
  have sep := CubicQuarticPenalty.component_gap g (squares qs) dg (squares_degree qs dq) K closed a
    ⟨ha.1.1,ha.2⟩ ((squares_zero qs a).2.mpr ha.1.2) (fun v _ => (squares_zero qs v).1)
    (fun v hv z => away v ⟨⟨hv.1,(squares_zero qs v).2.mp z⟩,hv.2⟩)
    (fun v hv z => best ⟨⟨hv.1,(squares_zero qs v).2.mp z⟩,hv.2⟩) nz
  have h0 : 0≤CubicQuarticPenalty.gapCap g (squares qs) := by
    have := weight_nonneg g; have := weight_nonneg (squares qs); unfold CubicQuarticPenalty.gapCap CubicPencilHeight.cap; positivity
  have hb : CubicQuarticPenalty.gapCap g (squares qs)≤bound g qs := by
    unfold CubicQuarticPenalty.gapCap bound CubicPencilHeight.cap
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ _ _ _
    · have := weight_nonneg g; have := weight_nonneg (squares qs); omega
    · linarith [(squares_mass qs).2]
  exact (one_div_le_one_div_of_le (by exact_mod_cast (show (0:ℤ)<CubicQuarticPenalty.gapCap g (squares qs)+1 by omega)) (add_le_add_right (by exact_mod_cast hb) 1)).trans_lt sep

theorem gap (g : Terms n) (qs : List (Terms n)) (dg : ∀ t∈g,degree t.2≤3) (dq : Quadratics qs)
    (a : V n) (ha : a∈feasible qs) (best : IsMinOn (eval g) (feasible qs) a) (nz : eval g a≠0) :
    1/((bound g qs:ℝ)+1) < |eval g a| := by
  exact component_gap g qs dg dq Set.univ isClosed_univ a ⟨ha,Set.mem_univ _⟩ (by simp) (by simpa using best) nz

theorem compact (qs : List (Terms n)) : IsCompact (feasible qs) := by
  have same : locus (squares qs)=feasible qs := by ext v; exact and_congr_right (fun _ => (squares_zero qs v).2)
  rw [←same]; exact compact_locus _

/-- If the positive part of a projected coordinate stays away from zero,
its distance has a uniform lower bound depending only on the equations. -/
theorem coordinate_floor (qs : List (Terms n)) (hq : Quadratics qs) (j : Fin n)
    (separated : ∃ r : ℝ,0 < r ∧ ∀ x∈feasible qs,0 < x j → r≤x j)
    (x : V n) (hx : x∈feasible qs) (xp : 0 < x j) :
    1/((bound (CubicComponentHeight.coordinate j) qs:ℝ)+1) < x j := by
  obtain ⟨r,rp,sep⟩ := separated
  let K := {v : V n | r/2≤v j}
  have cl : IsClosed K := isClosed_le continuous_const (continuous_apply j)
  have xK : x∈K := by have := sep x hx xp; change r/2≤x j; linarith
  obtain ⟨a,ha,best⟩ := ((compact qs).inter_right cl).exists_isMinOn ⟨x,hx,xK⟩ (continuous_apply j).continuousOn
  have away (v : V n) (hv : v∈feasible qs ∩ K) : v∈interior K := by
    have h : r/2≤v j := hv.2
    have z := sep v hv.1 (by linarith)
    have inside : v∈{u : V n | r/2 < u j} := by change r/2 < v j; linarith
    have sub : {u : V n | r/2 < u j} ⊆ K := by intro u hu; exact (show r/2 < u j from hu).le
    exact interior_maximal sub (isOpen_lt continuous_const (continuous_apply j)) inside
  have pos : 0 < a j := by have h : r/2≤a j := ha.2; linarith
  have cert := component_gap (CubicComponentHeight.coordinate j) qs (CubicComponentHeight.coordinate_degree j) hq K cl a ha away
    (by intro v hv; simpa [CubicComponentHeight.coordinate_eval] using (best hv : a j≤v j)) (by simp [CubicComponentHeight.coordinate_eval,pos.ne'])
  rw [CubicComponentHeight.coordinate_eval,abs_of_pos pos] at cert
  exact cert.trans_le (best ⟨hx,xK⟩)

end CubicQuadraticConstraints
