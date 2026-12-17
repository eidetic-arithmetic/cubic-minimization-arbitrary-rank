import TernaryCubicOptimizer

/-! A quadratic sign test validates diagonal descent for arbitrary input.
For a positive xyz leading monomial it always succeeds, for every rational
quadratic perturbation, even on inputs with unbounded negative values. -/
namespace TernaryBoundaryDescent
set_option maxHeartbeats 1200000
open CubicPolyhedra IntegerLineOptimizer TernarySlices CubicDifferences RationalProjection
open OneRecessionDirection TernaryCriticalDirection QuadraticPullback

def tail (B : ℕ) : HPoly 3 := (List.finRange 3).map fun i => ⟨-(axis i),-(B:ℚ)⟩
theorem tail_spec (B : ℕ) (x : Point 3) : inPoly (tail B) (rational x) ↔ ∀ i,(B:ℤ) ≤ x i := by
  simp only [tail,inPoly,List.forall_mem_map,List.mem_finRange,true_implies,neg_dot,axis_eval,neg_le_neg_iff,rational]
  constructor <;> intro h i <;> exact_mod_cast h i

@[irreducible] def stripWidth (B : ℕ) : Point 3 := fun _ => ((B+1:ℕ):ℤ)
abbrev boundary (f : Objective 3) (B : ℕ) := unionSolve f (faces (stripWidth B))

theorem boundary_dominates (f : Objective 3) (B : ℕ)
    (h : ∀ y,(∀ i,(B:ℤ) ≤ y i) → evaluate f y ≤ evaluate f (y+1)) :
    ∀ x,nonneg x → ∃ y,Covered (faces (stripWidth B)) y ∧ evaluate f y ≤ evaluate f x := by
  intro x
  induction x using (measure (fun x : Point 3 => (x 0).toNat)).wf.induction with
  | h x ih =>
    intro hx
    by_cases hm : Covered (faces (stripWidth B)) x
    · exact ⟨_,hm,le_rfl⟩
    have above (i) : (B:ℤ)<x i := by
      by_contra! hh
      apply hm; apply (faces_spec ..).2; refine ⟨hx,i,?_⟩
      simpa [stripWidth] using (show x i<((B+1:ℕ):ℤ) by omega)
    let y := x-1
    have hy (i) : (B:ℤ) ≤ y i := by change (B:ℤ) ≤ x i-1; have := above i; omega
    have hlt : (y 0).toNat<(x 0).toNat := by change (x 0-1).toNat<_; have := above 0; omega
    obtain ⟨z,hz,hv⟩ := ih y hlt (fun i => (Int.natCast_nonneg _).trans (hy i))
    have he := h y hy
    rw [show y+1=x by exact sub_add_cancel ..] at he
    exact ⟨z,hz,hv.trans he⟩

theorem retain_faces (f : Objective 3) (v : Point 3)
    (hd : ∀ x,nonneg x → ∃ y,Covered (faces v) y ∧ evaluate f y ≤ evaluate f x) :
    Correct (evaluate f) nonneg (unionSolve f (faces v)) :=
  BinaryQuadraticMinimum.dominated (union_correct f _ (faces_rank v))
    (fun x hx => ((faces_spec v x).1 hx).1) hd

theorem boundary_correct (f : Objective 3) (B : ℕ)
    (h : ∀ y,(∀ i,(B:ℤ) ≤ y i) → evaluate f y ≤ evaluate f (y+1)) :
    Correct (evaluate f) nonneg (boundary f B) := retain_faces f (stripWidth B) (boundary_dominates f B h)

def check (f : Objective 3) (B : ℕ) := improves f 1 (tail B)
theorem check_iff (f : Objective 3) (B : ℕ) :
    check f B=true ↔ ∀ y,(∀ i,(B:ℤ) ≤ y i) → evaluate f y ≤ evaluate f (y+1) := by
  simp only [check,improves_iff,tail_spec]

def checked (f : Objective 3) (B : ℕ) : Option (Answer (Point 3)) :=
  if check f B then some (boundary f B) else none

theorem checked_sound (f : Objective 3) (B : ℕ) {r} (h : checked f B=some r) :
    Correct (evaluate f) nonneg r := by
  unfold checked at h; split at h
  · cases h; exact boundary_correct f B ((check_iff ..).1 ‹_›)
  · cases h

def product (a : ℚ) (g : Objective 3) : Objective 3 := (a,.cubic 0 1 2)::g
def first (a : ℚ) (g : Objective 3) (i : Fin 3) := a+(TernaryQuadratic.jet (quadraticPart g) 1).a i
def zero (a : ℚ) (g : Objective 3) := a+(TernaryQuadratic.jet (quadraticPart g) 1).b

theorem product_difference (a : ℚ) (g : Objective 3) (hg : (asPolynomial g).totalDegree ≤ 2) (x : Point 3) :
    evaluate (product a g) (x+1)-evaluate (product a g) x=
      a*((x 0:ℚ)*x 1+(x 1:ℚ)*x 2+(x 2:ℚ)*x 0)+
      first a g 0*x 0+first a g 1*x 1+first a g 2*x 2+zero a g := by
  have he := TernaryQuadratic.jet_value (quadraticPart g) (1:Point 3) x (quadraticPart_low g)
  rw [delta_eval,quadraticPart_eval g hg,quadraticPart_eval g hg] at he
  change a*(Monomial.cubic 0 1 2).eval (x+1)+evaluate g (x+1)-(a*(Monomial.cubic 0 1 2).eval x+evaluate g x)=_
  simp only [Monomial.eval,Pi.add_apply,Pi.one_apply,Int.cast_add,Int.cast_one]
  simp only [TernaryQuadratic.Aff.val,dot,rational,Fin.sum_univ_three] at he
  unfold first zero; linarith only [he]

def productWidth (a : ℚ) (g : Objective 3) : ℕ :=
  1+⌈(|first a g 0|+|first a g 1|+|first a g 2|+|zero a g|)/a⌉₊

theorem product_correct (a : ℚ) (ha : 0<a) (g : Objective 3) (hg : (asPolynomial g).totalDegree ≤ 2) :
    Correct (evaluate (product a g)) nonneg (boundary (product a g) (productWidth a g)) := by
  apply boundary_correct (product a g) (productWidth a g)
  intro x hx
  let B := productWidth a g
  have hB : (1:ℚ) ≤ B := by exact_mod_cast (show 1 ≤ productWidth a g by unfold productWidth; omega)
  have hX (i) : (B:ℚ) ≤ x i := by exact_mod_cast hx i
  have hp (i) : (0:ℚ) ≤ x i := (by linarith : (0:ℚ) ≤ B).trans (hX i)
  let U := first a g 0
  let V := first a g 1
  let W := first a g 2
  let T := zero a g
  have hb : |U|+|V|+|W|+|T| ≤ a*B := by
    have h₀ := (div_le_iff₀ ha).1 (Nat.le_ceil ((|U|+|V|+|W|+|T|)/a))
    change _ ≤ a*((1+⌈(|U|+|V|+|W|+|T|)/a⌉₊:ℕ):ℚ)
    push_cast; linarith
  have mulB (i) : a*B ≤ a*(x i:ℚ) := mul_le_mul_of_nonneg_left (hX i) ha.le
  have u : |U|+|T| ≤ a*(x 1:ℚ) := by linarith [mulB 1,abs_nonneg V,abs_nonneg W]
  have v : |V| ≤ a*(x 2:ℚ) := by linarith [mulB 2,abs_nonneg U,abs_nonneg T,abs_nonneg W]
  have w : |W| ≤ a*(x 0:ℚ) := by linarith [mulB 0,abs_nonneg U,abs_nonneg T,abs_nonneg V]
  have uu := mul_le_mul_of_nonneg_right u (hp 0)
  have vv := mul_le_mul_of_nonneg_right v (hp 1)
  have ww := mul_le_mul_of_nonneg_right w (hp 2)
  have lin (c : ℚ) (i) := mul_le_mul_of_nonneg_right (neg_le_abs c) (hp i)
  have tt := mul_le_mul_of_nonneg_left (hB.trans (hX 0)) (abs_nonneg T)
  have he := product_difference a g hg x
  change _=a*(_+_+_)+U*_+V*_+W*_+T at he
  nlinarith only [he,uu,vv,ww,lin U 0,lin V 1,lin W 2,tt,neg_le_abs T]

end TernaryBoundaryDescent
