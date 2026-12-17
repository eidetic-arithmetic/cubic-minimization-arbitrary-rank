import TernaryCoerciveCells

/-! Affine lattice descent in the norm case. Away from the image of an
improving integral affine substitution only four rational polyhedra remain.
Their minima are computed using the positive-leading cone algorithm. -/
namespace TernaryUnitDescent
open CubicPolyhedra RationalProjection IntegerLineOptimizer OneRecessionDirection
open TernarySlices TernaryLeading IntegerPolyhedronFeasibility

abbrev Rows := Fin 3 → Point 3

def image (B : Rows) (s x : Point 3) : Point 3 := fun i => s i+sumZ (B i) x
def realImage (B : Rows) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => ∑ j,(B i j:ℝ)*x j
def size (x : Point 3) : ℤ := ∑ i,x i
def lost (B : Rows) (s : Point 3) (i : Fin 3) : HPoly 3 :=
  ⟨rational (B i),(-1:ℚ)-(s i:ℚ)⟩ :: orthant 3
def stagnant (B : Rows) (s : Point 3) : HPoly 3 :=
  ⟨fun j => (1:ℚ)-∑ i,(B i j:ℚ),(size s:ℚ)⟩ :: orthant 3
def shell (B : Rows) (s : Point 3) := stagnant B s :: (List.finRange 3).map (lost B s)

theorem lost_spec (B : Rows) (s x : Point 3) (i : Fin 3) :
    inPoly (lost B s i) (rational x) ↔ nonneg x ∧ image B s x i<0 := by
  have hd : dot (rational (B i)) (rational x)=(sumZ (B i) x:ℚ) := by simp [dot,rational,sumZ]
  simp only [lost,inPoly,List.forall_mem_cons] 
  change (_ ∧ inPoly (orthant 3) (rational x)) ↔ _
  rw [orthant_spec,hd]
  have hi : (sumZ (B i) x:ℚ) ≤ -1-(s i:ℚ) ↔ sumZ (B i) x ≤ -1-s i := by exact_mod_cast Iff.rfl
  rw [hi]; unfold image; constructor <;> rintro ⟨h₁,h₂⟩
  · exact ⟨h₂,by omega⟩
  · exact ⟨by omega,h₁⟩

theorem stagnant_spec (B : Rows) (s x : Point 3) :
    inPoly (stagnant B s) (rational x) ↔ nonneg x ∧ size x ≤ size (image B s x) := by
  have hd : dot (fun j => (1:ℚ)-∑ i,(B i j:ℚ)) (rational x) =
      ((size x-∑ i,sumZ (B i) x:ℤ):ℚ) := by
    simp only [dot,rational,size,sumZ,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_add,Fin.sum_univ_three]; ring
  have he : size (image B s x)=size s+∑ i,sumZ (B i) x := by simp [size,image,Finset.sum_add_distrib]
  simp only [stagnant,inPoly,List.forall_mem_cons]
  change (_ ∧ inPoly (orthant 3) (rational x)) ↔ _
  rw [orthant_spec,hd,he]
  have hi : ((size x-∑ i,sumZ (B i) x:ℤ):ℚ) ≤ (size s:ℚ) ↔ size x-∑ i,sumZ (B i) x ≤ size s := by exact_mod_cast Iff.rfl
  rw [hi]; constructor <;> rintro ⟨h₁,h₂⟩
  · exact ⟨h₂,by omega⟩
  · exact ⟨by omega,h₁⟩

theorem shell_spec (B : Rows) (s x : Point 3) :
    Covered (shell B s) x ↔ nonneg x ∧ (¬nonneg (image B s x) ∨ size x ≤ size (image B s x)) := by
  simp only [Covered,shell,List.mem_cons,List.mem_map,List.mem_finRange,true_and,or_and_right,exists_or,
    exists_eq_left',stagnant_spec]
  constructor
  · rintro (h|⟨A,⟨i,rfl⟩,hh⟩)
    · obtain ⟨_,rfl,h⟩ := h
      exact ⟨((stagnant_spec ..).1 h).1,Or.inr ((stagnant_spec ..).1 h).2⟩
    · obtain ⟨hx,hn⟩ := (lost_spec ..).1 hh
      exact ⟨hx,Or.inl (fun ht => (not_lt_of_ge (ht i)) hn)⟩
  · rintro ⟨hx,hn|hh⟩
    · unfold nonneg at hn; push_neg at hn; obtain ⟨i,hi⟩ := hn
      exact Or.inr ⟨_,⟨i,rfl⟩,(lost_spec ..).2 ⟨hx,hi⟩⟩
    · exact Or.inl ⟨_,rfl,(stagnant_spec ..).2 ⟨hx,hh⟩⟩

theorem descent (f : Objective 3) (B : Rows) (s : Point 3)
    (hi : ∀ x,nonneg x → evaluate f (image B s x) ≤ evaluate f x) :
    ∀ x,nonneg x → ∃ y,Covered (shell B s) y ∧ evaluate f y ≤ evaluate f x := by
  intro x
  induction x using (measure (fun x => (size x).toNat)).wf.induction with
  | h x ih =>
    intro hx
    by_cases hm : Covered (shell B s) x
    · exact ⟨x,hm,le_rfl⟩
    have h := mt (shell_spec B s x).2 hm
    have hy : nonneg (image B s x) := by by_contra hh; exact h ⟨hx,Or.inl hh⟩
    have hl : size (image B s x)<size x := lt_of_not_ge (fun hh => h ⟨hx,Or.inr hh⟩)
    have hp : 0 ≤ size (image B s x) := Finset.sum_nonneg (fun i _ => hy i)
    obtain ⟨y,hw,he⟩ := ih (image B s x) (show (size (image B s x)).toNat<(size x).toNat by omega) hy
    exact ⟨y,hw,he.trans (hi x hx)⟩

/-- On every nonpositive direction the linear part maps strictly into the
orthant and strictly shortens the sum of coordinates. -/
def contracts (f : Objective 3) (B : Rows) := ∀ x : Fin 3 → ℝ,(∀ i,0 ≤ x i) → x≠0 →
    form f x ≤ 0 → (∀ j,0<realImage B x j) ∧ (∑ i,realImage B x i)<∑ i,x i

theorem orthant_rec {x : Fin 3 → ℝ} (h : x∈realRecession (orthant 3)) (i : Fin 3) : 0 ≤ x i := by
  have hh := h ⟨-(axis i),0⟩ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  fin_cases i <;> simpa [axis,Fin.sum_univ_three] using hh

theorem shell_positive (f : Objective 3) (B : Rows) (s : Point 3) (hc : contracts f B)
    (A) (ha : A∈shell B s) : TernaryCoerciveCells.onCone f A := by
  intro x hx hn
  by_contra! hh
  rcases List.mem_cons.mp ha with rfl|hm
  · have ho : x∈realRecession (orthant 3) := fun r hr => hx r (List.mem_cons_of_mem _ hr)
    have H := (hc x (orthant_rec ho) hn hh).2
    have hs := hx _ List.mem_cons_self
    change (∑ j,(((1:ℚ)-∑ i,(B i j:ℚ):ℚ):ℝ)*x j) ≤ 0 at hs
    simp only [Rat.cast_sub,Rat.cast_one,Rat.cast_sum,Rat.cast_intCast,sub_mul,one_mul,
      Finset.sum_sub_distrib,Finset.sum_mul] at hs
    rw [Finset.sum_comm (f:=fun j i => (B i j:ℝ)*x j)] at hs
    exact (not_lt_of_ge (sub_nonpos.mp hs)) H
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    have ho : x∈realRecession (orthant 3) := fun r hr => hx r (List.mem_cons_of_mem _ hr)
    have hs := hx _ List.mem_cons_self
    change (∑ j,((rational (B i) j:ℚ):ℝ)*x j) ≤ 0 at hs
    exact (not_lt_of_ge (show realImage B x i ≤ 0 by simpa [realImage,rational] using hs)) ((hc x (orthant_rec ho) hn hh).1 i)

def solvePieces (f : Objective 3) : (As : List (HPoly 3)) →
    (∀ A∈As,TernaryCoerciveCells.onCone f A) → Answer (Point 3)
  | [],_ => .empty
  | A::As,h => merge (evaluate f)
      (TernaryCoerciveCells.solve f A (TernaryQuadratic.rank_three A) (h _ List.mem_cons_self))
      (solvePieces f As (fun t ht => h t (List.mem_cons_of_mem _ ht)))

set_option maxHeartbeats 1200000 in
theorem pieces_correct (f : Objective 3) (As : List (HPoly 3)) (h) :
    Correct (evaluate f) (Covered As) (solvePieces f As h) := by
  induction As with
  | nil => simp [Covered,solvePieces,Correct]
  | cons A As ih =>
    convert merge_correct (TernaryCoerciveCells.solve_correct f A (TernaryQuadratic.rank_three A) (h _ List.mem_cons_self))
      (ih (fun t ht => h t (List.mem_cons_of_mem _ ht))) using 2
    simp [Covered,List.mem_cons,or_and_right,exists_or]

def solve (f : Objective 3) (B : Rows) (s : Point 3) (hc : contracts f B) :=
  solvePieces f (shell B s) (shell_positive f B s hc)

theorem solve_correct (f : Objective 3) (B : Rows) (s : Point 3) (hc : contracts f B)
    (hi : ∀ x,nonneg x → evaluate f (image B s x) ≤ evaluate f x) :
    Correct (evaluate f) nonneg (solve f B s hc) := by
  unfold solve
  exact BinaryQuadraticMinimum.dominated (pieces_correct f (shell B s) (shell_positive f B s hc)) (fun x hx => ((shell_spec B s x).1 hx).1)
    (descent f B s hi)

end TernaryUnitDescent
