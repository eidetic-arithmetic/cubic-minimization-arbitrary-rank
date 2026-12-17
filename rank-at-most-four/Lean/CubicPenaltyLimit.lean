import CubicBoxHeight

namespace CubicPenaltyLimit
open CubicDeformedBox Filter
open scoped BigOperators Topology
variable {n : ℕ}

def scale (k : ℤ) (f : Terms n) : Terms n := f.map (fun s => (k*s.1,s.2))
def perturbed (g q : Terms n) (k : ℤ) := g++scale k q

theorem scale_eval (k : ℤ) (q : Terms n) (x : V n) : eval (scale k q) x=(k:ℝ)*eval q x := by
  induction q with
  | nil => simp [scale,eval]
  | cons s q ih =>
    change ((k*s.1:ℤ):ℝ)*power s.2 x+eval (scale k q) x= (k:ℝ)*((s.1:ℝ)*power s.2 x+eval q x)
    rw [ih,Int.cast_mul]; ring

theorem perturbed_eval (g q : Terms n) (k : ℤ) (x : V n) :
    eval (perturbed g q k) x=eval g x+(k:ℝ)*eval q x := by
  change eval (g++scale k q) x=_
  rw [show eval (g++scale k q) x=eval g x+eval (scale k q) x by simp [eval],scale_eval]

theorem perturbed_degree (g q : Terms n) (k : ℤ) (hg : ∀ s∈g,degree s.2≤3) (hq : ∀ s∈q,degree s.2≤3) :
    ∀ s∈perturbed g q k,degree s.2≤3 := by
  intro s hs; rcases List.mem_append.mp hs with m|m
  · exact hg s m
  · obtain ⟨u,h,rfl⟩ := List.mem_map.mp m; exact hq u h

def locus (q : Terms n) := box n ∩ {x | eval q x=0}
theorem compact_locus (q : Terms n) : IsCompact (locus q) :=
  isCompact_Icc.inter_right (isClosed_eq (continuous_eval q) continuous_const)

/-- For a nonnegative penalty with a zero on the cube, critical values
of the ordinary cubics g+(m+1)q converge to the constrained minimum. -/
theorem limiting_values (g q : Terms n) (nonneg : ∀ x∈box n,0≤eval q x)
    (a : V n) (ha : a∈locus q) (best : IsMinOn (eval g) (locus q) a) :
    ∃ x : ℕ → V n, (∀ m,x m∈box n) ∧
      (∀ (m : ℕ) i,let p := perturbed g q ((m:ℤ)+1)
       (x m i)^5=(x m i)^4-((m:ℝ)+1)*(x m i*(x m i-1))*eval (derivativeTerms p i) (x m)) ∧
      Tendsto (fun m : ℕ => eval (perturbed g q ((m:ℤ)+1)) (x m)) atTop (𝓝 (eval g a)) := by
  classical
  let p := fun m : ℕ => perturbed g q ((m:ℤ)+1)
  have ex (m : ℕ) := approximation (p m)
  choose b hb mb data using ex
  choose x hx rel low hi using fun m : ℕ => data m ((m:ℝ)+1) (by positivity)
  refine ⟨x,hx,rel,?_⟩
  have upper (m : ℕ) : eval (p m) (x m) ≤ eval g a+n/(4*((m:ℝ)+1)) := by
    apply (hi m).trans (add_le_add_right _ _)
    have atA := mb m ha.1
    have zero : eval q a=0 := ha.2
    simpa [p,perturbed_eval,zero] using atA
  have slack : Tendsto (fun m : ℕ => (n:ℝ)/(4*((m:ℝ)+1))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(n:ℝ)/4)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using h
  apply tendsto_order.mpr
  constructor
  · intro l lt
    let bad := box n ∩ {v | eval g v≤l}
    by_cases h : bad.Nonempty
    · have compact : IsCompact bad := isCompact_Icc.inter_right (isClosed_le (continuous_eval g) continuous_const)
      obtain ⟨d,hd,md⟩ := compact.exists_isMinOn h (continuous_eval q).continuousOn
      have gap : 0 < eval q d := by
        apply lt_of_le_of_ne (nonneg d hd.1); intro z
        have := best (show d∈locus q from ⟨hd.1,z.symm⟩)
        exact (not_lt_of_ge (this.trans hd.2)) lt
      obtain ⟨b0,h0,min0,_⟩ := approximation g
      obtain ⟨T,hT⟩ := exists_nat_gt ((l-eval g b0)/eval q d)
      filter_upwards [eventually_ge_atTop T] with m hm
      by_cases hit : x m∈bad
      · have thresh := (div_lt_iff₀ gap).mp hT
        have le : (T:ℝ)≤(m:ℝ)+1 := by
          have h' : (T:ℝ)≤m := by exact_mod_cast hm
          linarith
        have gain := mul_le_mul le (md hit) gap.le (by positivity)
        have fl : eval g b0≤eval g (x m) := min0 (hx m)
        simp only [perturbed_eval,Int.cast_add,Int.cast_natCast,Int.cast_one]
        linarith only [fl,gain,thresh]
      · have below : l < eval g (x m) := lt_of_not_ge (fun v => hit ⟨hx m,v⟩)
        simp only [perturbed_eval,Int.cast_add,Int.cast_natCast,Int.cast_one]
        exact below.trans_le (le_add_of_nonneg_right (mul_nonneg (by positivity) (nonneg _ (hx m))))
    · filter_upwards with m
      have below : l < eval g (x m) := lt_of_not_ge (fun v => h ⟨x m,hx m,v⟩)
      simp only [perturbed_eval,Int.cast_add,Int.cast_natCast,Int.cast_one]
      exact below.trans_le (le_add_of_nonneg_right (mul_nonneg (by positivity) (nonneg _ (hx m))))
  · intro u gt
    have out := (tendsto_order.mp slack).2 (u-eval g a) (sub_pos.mpr gt)
    filter_upwards [out] with m hm
    exact (upper m).trans_lt (by linarith)

end CubicPenaltyLimit
