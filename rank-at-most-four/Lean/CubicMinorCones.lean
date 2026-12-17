import CubicMinorVertices
namespace CubicMinorCones
open CubicMinorVertices Matrix Set Filter Topology
variable {n : ℕ} {ι : Type*} [Fintype ι]

def row (M : ι → Fin n → ℤ) (s : Fin n → ℤ) : ι ⊕ (Fin n ⊕ Bool) → Fin n → ℤ
  | .inl i => M i
  | .inr (.inl i) => fun j => if j=i then -(s i) else 0
  | .inr (.inr true) => s
  | .inr (.inr false) => -s

def rhs : ι ⊕ (Fin n ⊕ Bool) → ℤ
  | .inr (.inr true) => 1
  | .inr (.inr false) => -1
  | _ => 0

theorem section_spec (M : ι → Fin n → ℤ) (s : Fin n → ℤ) (x : V n) :
    x∈feasible (row M s) rhs ↔ (∀ i,value (M i) x≤0) ∧
      (∀ i,0≤(s i:ℝ)*x i) ∧ value s x=1 := by
  have coord (i) : value (row M s (.inr (.inl i))) x= -((s i:ℝ)*x i) := by
    simp [row,value,apply_ite Int.cast,ite_mul]
  have neg : value (row M s (.inr (.inr false))) x= -value s x := by
    simp [row,value,Finset.sum_neg_distrib]
  constructor
  · intro h
    refine ⟨fun i => by simpa [row,rhs] using h (.inl i),fun i => ?_,le_antisymm ?_ ?_⟩
    · have z := h (.inr (.inl i)); rw [coord] at z; simpa [rhs] using z
    · simpa [row,rhs] using h (.inr (.inr true))
    · have z := h (.inr (.inr false)); rw [neg] at z; simpa [rhs] using z
  · rintro ⟨cone,pos,unit⟩ (i|⟨i|b⟩)
    · simpa [row,rhs] using cone i
    · rw [coord]; simpa [rhs] using pos i
    · cases b
      · rw [neg,unit]; norm_num [rhs]
      · simp [row,rhs,unit]

theorem section_compact (M : ι → Fin n → ℤ) (s : Fin n → ℤ) (sg : ∀ i,s i=1 ∨ s i= -1) :
    IsCompact (feasible (row M s) rhs) := by
  have closed : IsClosed (feasible (row M s) rhs) := by
    simp only [feasible,Set.setOf_forall]
    apply isClosed_iInter; intro i
    apply isClosed_le _ continuous_const
    unfold value; fun_prop
  apply (isCompact_Icc (a:=fun _ : Fin n => (-1:ℝ)) (b:=fun _ : Fin n => (1:ℝ))).of_isClosed_subset closed
  intro x hx
  obtain ⟨_,pos,total⟩ := (section_spec ..).1 hx
  have cap (i) : |x i|≤1 := by
    have h := Finset.single_le_sum (f:=fun j => (s j:ℝ)*x j) (fun j _ => pos j) (Finset.mem_univ i)
    change _≤value s x at h; rw [total] at h
    rcases sg i with eq|eq <;> have p := pos i <;> simp [eq] at h p
    · simpa [abs_of_nonneg p] using h
    · simpa [abs_of_nonpos p] using h
  exact ⟨fun i => (abs_le.mp (cap i)).1,fun i => (abs_le.mp (cap i)).2⟩

private theorem unit_independent {l : ℕ} (v : Fin l → V n) (s : Fin n → ℤ)
    (aff : AffineIndependent ℝ v) (one : ∀ i,value s (v i)=1) : LinearIndependent ℝ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c zero
  have h := congrArg (value s) zero
  simp only [value,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    Pi.zero_apply,mul_zero,Finset.sum_const_zero] at h
  have weights : ∑ i,c i=0 := by
    rw [Finset.sum_comm] at h
    calc
      _ = ∑ i,c i*value s (v i) := by simp [one]
      _ = _ := by
        convert h using 1
        simp only [value,Finset.mul_sum,mul_left_comm]
  apply (affineIndependent_iff_of_fintype ℝ v).mp aff c weights
  simpa [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ c v weights 0,
    Finset.weightedVSubOfPoint_apply] using zero

theorem decompose (M : ι → Fin n → ℤ) (S : ι → ℕ) (bound : ∀ i j,|M i j|≤(2:ℤ)^(S i))
    (x : V n) (nz : x≠0) (cone : ∀ i,value (M i) x≤0) :
    ∃ (l : ℕ) (u : Fin l → Fin n → ℤ) (w : Fin l → ℝ),
      LinearIndependent ℝ (fun j i => (u j i:ℝ)) ∧ (∀ j,0<w j) ∧
      (∀ j i,value (M i) (fun k => (u j k:ℝ))≤0) ∧
      (∀ j i,|u j i|≤2^height n (∑ i,S i)) ∧
      (∀ j i,x i=0 → u j i=0) ∧ (∀ j i,0≤x i → 0≤u j i) ∧
      (∑ j,w j • (fun i => (u j i:ℝ)))=x := by
  classical
  let s : Fin n → ℤ := fun i => if 0≤x i then 1 else -1
  have sg (i) : s i=1 ∨ s i= -1 := by dsimp [s]; split <;> simp
  have signed (i) : (s i:ℝ)*x i=|x i| := by
    by_cases h : 0≤x i <;> simp [s,h,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
  let T := value s x
  have tp : 0<T := by
    obtain ⟨i,ne⟩ : ∃ i,x i≠0 := by by_contra! z; exact nz (funext z)
    have le := Finset.single_le_sum (f:=fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    change 0<∑ j,(s j:ℝ)*x j; simp_rw [signed]; exact (abs_pos.mpr ne).trans_le le
  have scale (r : Fin n → ℤ) (t : ℝ) (y : V n) : value r (t • y)=t*value r y := by
    simp only [value,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]
  have normal : T⁻¹ • x ∈ feasible (row M s) rhs := by
    apply (section_spec ..).2
    refine ⟨fun i => by rw [scale]; exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr tp).le (cone i),
      fun i => ?_,by rw [scale]; exact inv_mul_cancel₀ tp.ne'⟩
    change 0≤(s i:ℝ)*(T⁻¹*x i); rw [mul_left_comm,signed]; positivity
  let cost : ι ⊕ (Fin n ⊕ Bool) → ℕ := Sum.elim S (fun _ => 0)
  have total : (∑ i,cost i)=∑ i,S i := by simp [cost,Fintype.sum_sum_type]
  have rb (i j) : |row M s i j|≤(2:ℤ)^(cost i) := by
    rcases i with i|⟨i|b⟩
    · exact bound _ _
    · rcases sg i with h|h <;> by_cases e : j=i <;> simp [row,e,h,cost]
    · cases b <;> rcases sg j with h|h <;> simp [row,h,cost]
  have bb (i : ι ⊕ (Fin n ⊕ Bool)) : |(rhs i : ℤ)|≤(2:ℤ)^(cost i) := by
    rcases i with i|⟨i|b⟩
    · simp [rhs]
    · simp [rhs]
    · cases b <;> simp [rhs,cost]
  obtain ⟨l,v,w,d,u,ind,pos,_,sum,all⟩ := small_simplex (row M s) rhs cost rb bb (section_compact M s sg) normal
  rw [total] at all
  have sec (j) := (section_spec ..).1 (all j).1.1
  have embed (j) : (fun i => (u j i:ℝ))=(d j:ℝ) • v j := funext (all j).2.2.2.2
  have dp (j) : (0:ℝ)<d j := by exact_mod_cast (all j).2.1
  have signU (j i) (non : 0≤x i) : 0≤u j i := by
    have vpos := (sec j).2.1 i; simp [s,non] at vpos
    have val := congrFun (embed j) i
    have h : (0:ℝ)≤(u j i:ℝ) := by rw [val]; exact mul_nonneg (dp j).le vpos
    exact_mod_cast h
  let c (j) := T*w j/(d j:ℝ)
  have positive (j) : 0<c j := div_pos (mul_pos tp (pos j)) (dp j)
  have recon : ∑ j,c j • (fun i => (u j i:ℝ))=x := by
    simp_rw [embed,smul_smul,show ∀ j,c j*(d j:ℝ)=T*w j from fun j => div_mul_cancel₀ _ (dp j).ne']
    calc
      _ = T • (∑ j,w j • v j) := by simp [Finset.smul_sum,smul_smul]
      _ = x := by rw [sum,smul_smul,mul_inv_cancel₀ tp.ne',one_smul]
  refine ⟨l,u,c,?_,positive,?_,fun j => (all j).2.2.2.1,?_,signU,recon⟩
  · have iv := unit_independent v s ind (fun j => (sec j).2.2)
    apply Fintype.linearIndependent_iff.mpr
    intro z hz j
    simp_rw [embed,smul_smul] at hz
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp iv _ hz j)).resolve_right (dp j).ne'
  · intro j i; rw [embed,scale]; exact mul_nonpos_of_nonneg_of_nonpos (dp j).le ((sec j).1 i)
  · intro j i xi
    have eq := congrFun recon i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,xi] at eq
    have z := Finset.single_le_sum (f:=fun j => c j*(u j i:ℝ)) (fun j _ => mul_nonneg (positive j).le (by exact_mod_cast signU j i xi.ge)) (Finset.mem_univ j)
    rw [eq] at z
    exact_mod_cast (le_antisymm (nonpos_of_mul_nonpos_right z (positive j)) (by exact_mod_cast signU j i xi.ge))

end CubicMinorCones
