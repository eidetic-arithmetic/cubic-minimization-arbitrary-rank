import CubicPenaltyLimit

namespace CubicLocalBox
open CubicDeformedBox CubicPenaltyLimit Filter Metric
open scoped Topology BigOperators
variable {n : ℕ}

theorem relations_near (p : Terms n) (N : ℝ) (hn : 0 < N) (x : V n) (hx : x∈box n)
    (K : Set (V n)) (near : K∈𝓝 x) (best : IsMinOn (cost p N) (box n ∩ K) x) (i : Fin n) :
    (x i)^5=(x i)^4-N*(x i*(x i-1))*eval (derivativeTerms p i) x := by
  by_cases z : x i=0
  · simp [z]
  by_cases o : x i=1
  · simp [o]
  have xi : x i∈Set.Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne (hx.1 i) (Ne.symm z),lt_of_le_of_ne (hx.2 i) o⟩
  let curve := fun t : ℝ => Function.update x i t
  have ci : Continuous curve := continuous_pi (fun j => by
    by_cases eq : j=i
    · subst j; simpa [curve] using (continuous_id : Continuous (fun t : ℝ => t))
    · simpa [curve,Function.update_of_ne eq] using (continuous_const : Continuous (fun _ : ℝ => x j)))
  have cen : curve (x i)=x := Function.update_eq_self ..
  have ck : ∀ᶠ t in 𝓝 (x i),curve t∈K := by apply ci.continuousAt; simpa [cen] using near
  have ext : IsLocalMin (fun t => cost p N (curve t)) (x i) := by
    filter_upwards [Ioo_mem_nhds xi.1 xi.2,ck] with t ht tk
    have b : curve t∈box n := by
      constructor <;> intro j <;> by_cases eq : j=i
      · subst j; simpa [curve] using ht.1.le
      · simpa [curve,Function.update_of_ne eq] using hx.1 j
      · subst j; simpa [curve] using ht.2.le
      · simpa [curve,Function.update_of_ne eq] using hx.2 j
    simpa only [cen] using (best ⟨b,tk⟩ : cost p N x≤cost p N (curve t))
  have quart (t : ℝ) : quartic (curve t)=t^4+∑ j∈Finset.univ.erase i,(x j)^4 := by
    unfold quartic; rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp only [curve,Function.update_self]
    congr 1; exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have der : HasDerivAt (fun t => quartic (curve t)) (4*(x i)^3) (x i) := by
    simp_rw [quart]; simpa using (hasDerivAt_pow 4 (x i)).add_const (∑ j∈Finset.univ.erase i,(x j)^4)
  have eq := ((slice_derivative p x i).add (der.div_const (4*N))).deriv.symm.trans ext.deriv_eq_zero
  field_simp [hn.ne'] at eq
  linear_combination (x i*(x i-1)/4)*eq

/-- The set K isolates a closed piece of the zero locus. Its boundary
inside the cube must contain no zero. Its defining data never occur in
the resulting critical equations or in their height bound. -/
theorem component_limits (g q : Terms n) (K : Set (V n)) (closed : IsClosed K)
    (a : V n) (ha : a∈box n ∩ K) (qa : eval q a=0) (nn : ∀ x∈box n ∩ K,0≤eval q x)
    (away : ∀ x∈box n ∩ K,eval q x=0 → x∈interior K)
    (best : ∀ v∈box n ∩ K,eval q v=0 → eval g a≤eval g v) :
    ∃ x : ℕ → V n, (∀ᶠ (m : ℕ) in atTop,∀ i,let p := perturbed g q ((m:ℤ)+1)
      (x m i)^5=(x m i)^4-((m:ℝ)+1)*(x m i*(x m i-1))*eval (derivativeTerms p i) (x m)) ∧
      Tendsto (fun m : ℕ => eval g (x m)) atTop (𝓝 (eval g a)) ∧
      Tendsto (fun m : ℕ => eval (perturbed g q ((m:ℤ)+1)) (x m)) atTop (𝓝 (eval g a)) := by
  classical
  let D := box n ∩ K
  have compact : IsCompact D := isCompact_Icc.inter_right closed
  let p := fun m : ℕ => perturbed g q ((m:ℤ)+1)
  let N := fun m : ℕ => (m:ℝ)+1
  have np (m) : 0 < N m := by dsimp [N]; positivity
  have ex (m) : ∃ x∈D,IsMinOn (cost (p m) (N m)) D x := by
    apply compact.exists_isMinOn ⟨a,ha⟩
    have qu : Continuous (@quartic n) := by unfold quartic; fun_prop
    exact ((continuous_eval _).add (qu.div_const _)).continuousOn
  choose x hx opt using ex
  have upper (m) : eval (p m) (x m)≤eval g a+n/(4*N m) := by
    have h := opt m ha
    change eval (p m) (x m)+quartic (x m)/(4*N m) ≤ eval (p m) a+quartic a/(4*N m) at h
    have ax : eval (p m) a=eval g a := by simp [p,perturbed_eval,qa]
    rw [ax] at h
    have den : 0≤4*N m := by have := np m; positivity
    exact (le_add_of_nonneg_right (div_nonneg (quartic_range (hx m).1).1 den)).trans
      (h.trans (add_le_add_left (div_le_div_of_nonneg_right (quartic_range ha.1).2 den) _))
  have slack : Tendsto (fun m : ℕ => (n:ℝ)/(4*N m)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(n:ℝ)/4)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [N,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using h
  have escapes (E : Set (V n)) (ec : IsCompact E) (sub : E⊆D) (no : ∀ v∈E,eval q v≠0) :
      ∀ᶠ m in atTop,x m∉E := by
    by_cases ne : E.Nonempty
    · obtain ⟨b,hb,mb⟩ := ec.exists_isMinOn ne (continuous_eval q).continuousOn
      have gap := lt_of_le_of_ne (nn b (sub hb)) (Ne.symm (no b hb))
      obtain ⟨v,_,minv,_⟩ := approximation g
      obtain ⟨T,bT⟩ := exists_nat_gt ((eval g a+1-eval g v)/eval q b)
      have less := (tendsto_order.mp slack).2 1 zero_lt_one
      filter_upwards [eventually_ge_atTop T,less] with m hm sm bad
      have Q : eval q b≤eval q (x m) := mb bad
      have G : eval g v≤eval g (x m) := minv (hx m).1
      have le : (T:ℝ)≤N m := by
        have h : (T:ℝ)≤m := by exact_mod_cast hm
        dsimp [N]; linarith
      have lower := mul_le_mul le Q gap.le (np m).le
      have U := upper m
      simp only [p,perturbed_eval,Int.cast_add,Int.cast_natCast,Int.cast_one] at U
      change _+N m*eval q (x m)≤_ at U
      have bnd := (div_lt_iff₀ gap).mp bT
      have impossible : eval g a+1 < eval g a+1 := calc
        _ < eval g v+(T:ℝ)*eval q b := by linarith only [bnd]
        _ ≤ _ := add_le_add G lower
        _ ≤ _ := U
        _ < _ := add_lt_add_left sm _
      exact lt_irrefl _ impossible
    · exact .of_forall (fun m bad => ne ⟨x m,bad⟩)
  have localEq : ∀ᶠ (m : ℕ) in atTop,∀ i,(x m i)^5=(x m i)^4-N m*(x m i*(x m i-1))*eval (derivativeTerms (p m) i) (x m) := by
    let E := D ∩ (interior K)ᶜ
    have exit := escapes E (compact.inter_right isOpen_interior.isClosed_compl) Set.inter_subset_left
      (fun v hv z => hv.2 (away v hv.1 z))
    filter_upwards [exit] with m hm i
    have inside : x m∈interior K := by by_contra no; exact hm ⟨hx m,no⟩
    exact relations_near _ _ (np m) _ (hx m).1 K (mem_interior_iff_mem_nhds.mp inside) (opt m) i
  have non (m) : eval g (x m)≤eval (p m) (x m) := by
    simp only [p,perturbed_eval,Int.cast_add,Int.cast_natCast,Int.cast_one]
    exact le_add_of_nonneg_right (mul_nonneg (np m).le (nn _ (hx m)))
  have obs : Tendsto (fun m => eval g (x m)) atTop (𝓝 (eval g a)) := by
    apply tendsto_order.mpr
    constructor
    · intro l lt
      let E := D ∩ {v | eval g v≤l}
      have exit := escapes E (compact.inter_right (isClosed_le (continuous_eval g) continuous_const)) Set.inter_subset_left
        (fun v hv z => (not_le_of_gt lt) ((best v hv.1 z).trans hv.2))
      filter_upwards [exit] with m hm
      exact lt_of_not_ge (fun v => hm ⟨hx m,v⟩)
    · intro u gt
      have out := (tendsto_order.mp slack).2 (u-eval g a) (sub_pos.mpr gt)
      filter_upwards [out] with m hm
      exact (non m).trans_lt ((upper m).trans_lt (by linarith))
  have up : Tendsto (fun m => eval g a+n/(4*N m)) atTop (𝓝 (eval g a)) := by
    simpa using (tendsto_const_nhds (x:=eval g a)).add slack
  exact ⟨x,localEq,obs,tendsto_of_tendsto_of_tendsto_of_le_of_le obs up non upper⟩

theorem component_values (g q : Terms n) (K : Set (V n)) (closed : IsClosed K)
    (a : V n) (ha : a∈box n ∩ K) (qa : eval q a=0) (nn : ∀ x∈box n ∩ K,0≤eval q x)
    (away : ∀ x∈box n ∩ K,eval q x=0 → x∈interior K)
    (best : ∀ v∈box n ∩ K,eval q v=0 → eval g a≤eval g v) :
    ∃ x : ℕ → V n, (∀ᶠ (m : ℕ) in atTop,∀ i,let p := perturbed g q ((m:ℤ)+1)
      (x m i)^5=(x m i)^4-((m:ℝ)+1)*(x m i*(x m i-1))*eval (derivativeTerms p i) (x m)) ∧
      Tendsto (fun m : ℕ => eval (perturbed g q ((m:ℤ)+1)) (x m)) atTop (𝓝 (eval g a)) := by
  obtain ⟨x,r,_,lim⟩ := component_limits g q K closed a ha qa nn away best
  exact ⟨x,r,lim⟩

end CubicLocalBox
