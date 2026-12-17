import TernarySlices
import CubicDifferences
import QuadraticEndpointDescent

/-! Descent to rank-two polyhedra in an integral nonnegative direction.
The second-difference test allows a genuinely quadratic transverse slope.
The affine first-difference test includes constant positive curvature. -/
namespace TernaryLineDescent
open CubicPolyhedra RationalProjection IntegerLineOptimizer TernarySlices CubicDifferences

theorem ray_succ {n : ℕ} (y v : Point n) (k : ℕ) :
    line y v ((k+1:ℕ):ℤ) = line y v k + v := by
  funext i; simp [line,add_mul,add_assoc]

@[simp] theorem line_zero {n : ℕ} (y v : Point n) : line y v 0=y := by
  funext i; simp [line]

theorem line_one {n : ℕ} (y v : Point n) : line y v 1=y+v := by
  funext i; simp [line]

theorem ray_nonneg {n : ℕ} {y v : Point n} (hy : nonneg y) (hv : nonneg v) (k : ℕ) :
    nonneg (line y v k) := fun i => add_nonneg (hy i) (mul_nonneg (Int.natCast_nonneg _) (hv i))

theorem split {n : ℕ} {v x : Point n} (hv : v≠0) (hn : nonneg v) (hx : nonneg x) :
    ∃ y, Covered (faces v) y ∧ ∃ m : ℕ, line y v m=x := by
  have hpos : ∃ i,0<v i := by
    by_contra! hh
    exact hv (funext fun i => le_antisymm (hh i) (hn i))
  have hneg : ∃ i, (-v) i<0 := hpos.imp (fun i hi => by simpa)
  obtain ⟨hy,i,hi⟩ := QuadraticEndpointDescent.endpoint_spec hx hneg
  let y := QuadraticEndpointDescent.endpoint x (-v)
  refine ⟨y,(faces_spec _ _).2 ⟨hy,i,?_⟩,QuadraticEndpointDescent.lastStep x (-v),?_⟩
  · simpa only [y,Pi.neg_apply,abs_neg,Int.natCast_natAbs] using hi
  · funext i
    simp [y,QuadraticEndpointDescent.endpoint,line,Pi.neg_apply]

theorem ray_dot {n : ℕ} (a : Fin n → ℚ) (y v : Point n) (t : ℕ) :
    dot a (rational (line y v t))=dot a (rational y)+(t:ℚ)*dot a (rational v) := by
  simp only [dot,rational,line,Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]

theorem sequence_min (F : ℕ → ℚ) (a b : ℚ) (ha : 0<a)
    (h : ∀ k, F (k+1)-F k=b+k*a) :
    ∃ k, (∀ m, F k≤F m) ∧ (k=0 ∨ (0≤b+k*a ∧ b+k*a≤a)) := by
  have ex : ∃ k : ℕ, 0≤b+k*a := by
    obtain ⟨k,hk⟩ := exists_nat_gt (-b/a)
    have := (div_lt_iff₀ ha).mp hk
    exact ⟨k,by linarith⟩
  let k := Nat.find ex
  have hk : 0≤b+k*a := Nat.find_spec ex
  have before (j : ℕ) (hj : j<k) : b+j*a<0 := lt_of_not_ge (Nat.find_min ex hj)
  have lower (m : ℕ) (hm : m≤k) : ∀ (j : ℕ), (j ≤ m) → F m ≤ F j := by
    induction m with
    | zero => intro j hj; obtain rfl := Nat.eq_zero_of_le_zero hj; rfl
    | succ m ih =>
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|hl
      · exact le_rfl
      · have hstep := before m (by omega)
        exact (show F (m+1)≤F m by linarith [h m]).trans (ih (by omega) j (by omega))
  refine ⟨k,fun m => ?_,?_⟩
  · rcases le_total m k with hm|hm
    · exact lower k le_rfl m hm
    · induction m,hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        have ht := mul_le_mul_of_nonneg_right (show (k:ℚ)≤ m by exact_mod_cast hm) ha.le
        exact ih.trans (by linarith [h m])
  · cases he : k with
    | zero => exact Or.inl rfl
    | succ j =>
      have hj := before j (by omega)
      rw [he,Nat.cast_succ] at hk
      exact Or.inr ⟨by simpa only [Nat.cast_succ] using hk,by rw [Nat.cast_succ]; linarith⟩

theorem sequence_down (F : ℕ → ℚ) (a b : ℚ) (ha : a<0)
    (h : ∀ k,F (k+1)-F k=b+k*a) (B : ℚ) : ∃ k,F k<B := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((b+1)/(-a))
  have hs := (div_lt_iff₀ (neg_pos.mpr ha)).mp hk
  have decay (m : ℕ) : F (k+m) ≤ F k - m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have ht := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) m) ha.le
      have he := h (k+m)
      rw [Nat.cast_add,add_mul] at he
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (F k-B)
  exact ⟨_,(decay m).trans_lt (by linarith)⟩

def negative {n : ℕ} (g : Objective n) : Answer (Point n) → Bool
  | .empty => false
  | .unbounded => true
  | .minimum x => decide (evaluate g x<0)

theorem negative_spec {n : ℕ} (g : Objective n) (D : Point n → Prop) (a)
    (h : Correct (evaluate g) D a) : negative g a=true ↔ ∃ x,D x ∧ evaluate g x<0 := by
  cases a with
  | empty => simp only [negative,Bool.false_eq_true,false_iff]; rintro ⟨x,hx,-⟩; exact h x hx
  | unbounded => exact ⟨fun _ => h 0,fun _ => rfl⟩
  | minimum w =>
    simp only [negative,decide_eq_true_eq]
    exact ⟨fun hw => ⟨w,h.1,hw⟩,fun ⟨x,hx,ht⟩ => (h.2 _ hx).trans_lt ht⟩

def linearFibers (f : Objective 3) (v : Point 3) : Answer (Point 3) :=
  let g := delta f v
  let slices := faces v
  if negative g (unionSolve g slices) then .unbounded else unionSolve f slices

theorem linearFibers_correct (f : Objective 3) {v : Point 3} (hv : v≠0) (hn : nonneg v)
    (hinv : ∀ x, evaluate (delta f v) (x+v)=evaluate (delta f v) x) :
    Correct (evaluate f) nonneg (linearFibers f v) := by
  let g := delta f v
  have rayg (y) (k : ℕ) : evaluate g (line y v k)=evaluate g y := by
    induction k with
    | zero => simp [line]
    | succ k ih => rw [ray_succ,hinv]; exact ih
  have rayf (y) (k : ℕ) : evaluate f (line y v k)=evaluate f y+(k:ℚ)*evaluate g y := by
    induction k with
    | zero => simp [line]
    | succ k ih =>
      have he := delta_eval f v (line y v k)
      change evaluate g (line y v k)=_ at he
      rw [rayg,← ray_succ,ih] at he
      simp only [Nat.cast_succ] at he ⊢; linarith
  have hg := negative_spec g _ _ (union_correct g (faces v) (faces_rank v))
  change Correct _ _ (if negative g (unionSolve g (faces v)) then _ else _)
  split <;> rename_i h
  · obtain ⟨y,hy,hs⟩ := hg.mp h
    intro B
    obtain ⟨k,hk⟩ := exists_nat_gt ((evaluate f y-B)/(-evaluate g y))
    have ht := (div_lt_iff₀ (neg_pos.mpr hs)).mp hk
    exact ⟨_,ray_nonneg ((faces_spec ..).1 hy).1 hn k,by rw [rayf]; linarith⟩
  · apply BinaryQuadraticMinimum.dominated (union_correct f _ (faces_rank v))
      (fun y hy => ((faces_spec ..).1 hy).1)
    intro x hx
    obtain ⟨y,hy,m,rfl⟩ := split hv hn hx
    have hpos : 0≤evaluate g y := le_of_not_gt (fun hbad => h (hg.mpr ⟨y,hy,hbad⟩))
    exact ⟨y,hy,by rw [rayf]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hpos)⟩

def affineFibers (f : Objective 3) (v : Point 3) (a : Fin 3 → ℚ) (b : ℚ) : Answer (Point 3) :=
  let c := dot a (rational v)
  if c<0 then .unbounded
  else if c=0 then linearFibers f v
  else unionSolve f (slab a (-b) (c-b) (orthant 3) :: faces v)

set_option maxHeartbeats 1000000 in
theorem affineFibers_correct (f : Objective 3) {v : Point 3} (hv : v≠0) (hn : nonneg v)
    (a : Fin 3 → ℚ) (b : ℚ) (h : ∀ x, evaluate (delta f v) x=b+dot a (rational x)) :
    Correct (evaluate f) nonneg (affineFibers f v a b) := by
  let c := dot a (rational v)
  have step (y) (k : ℕ) : evaluate f (line y v (k+1:ℕ))-evaluate f (line y v k)=
      (b+dot a (rational y))+(k:ℚ)*c := by
    rw [ray_succ,← delta_eval,h,ray_dot]; ring
  by_cases hc : c<0
  · simp only [affineFibers,show dot a (rational v)=c from rfl,if_pos hc,Correct]
    intro B
    obtain ⟨k,hk⟩ := sequence_down (fun k : ℕ => evaluate f (line 0 v k)) c _ hc (step 0) B
    exact ⟨_,ray_nonneg (y:=0) (fun i => le_rfl) hn k,hk⟩
  by_cases hz : c=0
  · have ha : ∀ x, evaluate (delta f v) (x+v)=evaluate (delta f v) x := by
      intro x; rw [h,h]
      have ht := ray_dot a x v 1
      rw [show dot a (rational v)=c from rfl,hz] at ht
      simpa only [Nat.cast_one,line_one,mul_zero,add_zero] using congrArg (b+·) ht
    simpa only [affineFibers,show dot a (rational v)=c from rfl,if_neg hc,if_pos hz] using linearFibers_correct f hv hn ha
  have hp : 0<c := lt_of_le_of_ne (le_of_not_gt hc) (Ne.symm hz)
  have hne : a≠0 := by rintro rfl; simp [c,dot] at hz
  let S := slab a (-b) (c-b) (orthant 3)
  have hS : OneRecessionDirection.rank S≤2 := slab_rank a hne _ _ _ 
  have hs : ∀ A∈S::faces v,OneRecessionDirection.rank A≤2 := by
    intro A hA; rcases List.mem_cons.mp hA with rfl|hm
    · exact hS
    · exact faces_rank v A hm
  simp only [affineFibers,show dot a (rational v)=c from rfl,if_neg hc,if_neg hz]
  apply BinaryQuadraticMinimum.dominated (union_correct f (S::faces v) hs)
  · rintro x ⟨A,hm,hx⟩
    rcases List.mem_cons.mp hm with rfl|hh
    · exact (orthant_spec _).1 ((slab_spec ..).1 hx).2
    · exact ((faces_spec ..).1 ⟨_,hh,hx⟩).1
  · intro x hx
    obtain ⟨y,hy,m,rfl⟩ := split hv hn hx
    obtain ⟨k,hmin,he⟩ := sequence_min (fun k : ℕ => evaluate f (line y v k)) c _ hp (step y)
    refine ⟨_,?_,hmin m⟩
    rcases he with rfl|he
    · obtain ⟨A,ha,hh⟩ := hy
      exact ⟨A,List.mem_cons_of_mem _ ha,by simpa [line] using hh⟩
    · refine ⟨S,List.mem_cons_self,(slab_spec ..).2 ⟨?_,(orthant_spec _).2 (ray_nonneg ((faces_spec ..).1 hy).1 hn k)⟩⟩
      rw [ray_dot]; constructor <;> linarith

end TernaryLineDescent
