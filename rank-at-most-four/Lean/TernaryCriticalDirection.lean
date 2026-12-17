import TernaryQuadratic

/-! Constant second differences along an integral direction. Positive
curvature and a lower bound for the transverse quadratic slope give an
explicit finite width; that lower bound is itself computed on binary slices. -/
namespace TernaryCriticalDirection
open CubicPolyhedra IntegerLineOptimizer RationalProjection TernarySlices CubicDifferences TernaryLineDescent

def constantTest {n : ℕ} (g : Objective n) : Bool :=
  zeroTest ((-constantCoeff g,.constant)::g)

theorem constant_spec {n : ℕ} (g : Objective n) (h : constantTest g=true) (x : Point n) :
    evaluate g x=constantCoeff g := by
  have he := zero_eval h x
  change -constantCoeff g*1+evaluate g x=0 at he
  linarith

theorem step_rule (f : Objective 3) (v y : Point 3) (c : ℚ)
    (h : ∀ x,evaluate (delta (delta f v) v) x=c) (k : ℕ) :
    evaluate f (line y v (k+1:ℕ))-evaluate f (line y v k)=evaluate (delta f v) y+(k:ℚ)*c := by
  rw [ray_succ,← delta_eval]
  induction k with
  | zero => simp
  | succ k ih =>
    have he := h (line y v k)
    rw [delta_eval,← ray_succ,ih] at he
    push_cast at he ⊢; linarith

def width (b c : ℚ) := ⌈-b/c⌉₊
def widen (v : Point 3) (N : ℕ) : Point 3 := fun i => ((N+1:ℕ):ℤ)*v i

theorem wide_spec {v y : Point 3} {m N : ℕ} (hn : nonneg v) (hy : Covered (faces v) y)
    (hm : m ≤ N) : Covered (faces (widen v N)) (line y v m) := by
  obtain ⟨hy,i,hi⟩ := (faces_spec ..).1 hy
  refine (faces_spec ..).2 ⟨ray_nonneg hy hn _,i,?_⟩
  have hvi := hn i
  have hv : |v i|=v i := abs_of_nonneg hvi
  have hw : 0 ≤ widen v N i := mul_nonneg (Int.natCast_nonneg _) hvi
  rw [Int.natCast_natAbs,abs_of_nonneg hw]
  rw [Int.natCast_natAbs,hv] at hi
  change y i+(m:ℤ)*v i<((N+1:ℕ):ℤ)*v i
  push_cast
  have := mul_le_mul_of_nonneg_right (show (m:ℤ) ≤ N by exact_mod_cast hm) hvi
  linarith

theorem positive_descent (f : Objective 3) {v : Point 3} (hv : v≠0) (hn : nonneg v)
    {b c : ℚ} (hc : 0<c) (h : ∀ x,evaluate (delta (delta f v) v) x=c)
    (hb : ∀ y,Covered (faces v) y → b ≤ evaluate (delta f v) y) :
    Correct (evaluate f) nonneg (unionSolve f (faces (widen v (width b c)))) := by
  let N := width b c
  have hN : -b ≤ (N:ℚ)*c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  apply BinaryQuadraticMinimum.dominated (union_correct f _ (faces_rank _))
    (fun x hx => ((faces_spec ..).1 hx).1)
  intro x hx
  obtain ⟨y,hy,k,rfl⟩ := TernaryLineDescent.split hv hn hx
  by_cases hk : k ≤ N
  · exact ⟨_,wide_spec hn hy hk,le_rfl⟩
  · have hn' : N ≤ k := by omega
    refine ⟨line y v N,wide_spec hn hy le_rfl,?_⟩
    clear hx hk
    induction k,hn' using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have he := step_rule f v y c h k
      have hs := mul_le_mul_of_nonneg_right (show (N:ℚ) ≤ k by exact_mod_cast hk) hc.le
      exact le_trans ih (by linarith [hb y hy])

def along (f : Objective 3) (v : Point 3) : Option (Answer (Point 3)) :=
  let g := delta f v
  let d := delta g v
  let c := constantCoeff d
  if v=0 ∨ ¬∀ i,0 ≤ v i then none
  else if affineTest g then some (affineFibers f v (linearCoeff g) (constantCoeff g))
  else if constantTest d then
    if c<0 then some .unbounded
    else if c=0 then some (linearFibers f v)
    else match unionSolve g (faces v) with
      | .minimum y => some (unionSolve f (faces (widen v (width (evaluate g y) c))))
      | _ => none
  else none

theorem along_sound (f : Objective 3) (v : Point 3) {a} (ha : along f v=some a) :
    Correct (evaluate f) nonneg a := by
  unfold along at ha
  dsimp only at ha
  split at ha
  · cases ha
  rename_i hv
  push_neg at hv
  obtain ⟨hv,hn⟩ := hv
  split at ha
  · cases ha; exact affineFibers_correct f hv hn _ _ (affine_spec _ ‹_›)
  split at ha
  · rename_i hd
    have h := constant_spec _ hd
    split at ha
    · rename_i hc
      cases ha; intro B
      obtain ⟨k,hk⟩ := sequence_down (fun k : ℕ => evaluate f (line 0 v k)) _ _ hc (step_rule f v 0 _ h) B
      exact ⟨_,ray_nonneg (y:=0) (fun i => le_rfl) hn k,hk⟩
    rename_i hc
    split at ha
    · rename_i hz
      cases ha
      apply linearFibers_correct f hv hn
      intro x; have he := h x; rw [delta_eval,hz] at he; linarith
    rename_i hz
    split at ha
    · rename_i y he
      cases ha
      have hh := union_correct (delta f v) _ (faces_rank v)
      rw [he] at hh
      exact positive_descent f hv hn (lt_of_le_of_ne (le_of_not_gt hc) (Ne.symm hz)) h hh.2
    · cases ha
  · cases ha

/-- A single proposed move can be checked throughout an arbitrary rational
ternary polyhedron, including on its unbounded lattice components. -/
def improves (f : Objective 3) (v : Point 3) (A : HPoly 3) : Bool :=
  let g := delta f v
  !(negative g (TernaryQuadratic.solve g A))

theorem improves_iff (f : Objective 3) (v : Point 3) (A : HPoly 3) :
    improves f v A=true ↔ ∀ x,inPoly A (rational x) → evaluate f x ≤ evaluate f (x+v) := by
  have hh := negative_spec _ _ _ (TernaryQuadratic.solve_correct (delta f v)
    (QuadraticPullback.encoding_sound _ (delta_low f v)) A (TernaryQuadratic.rank_three A))
  simp only [improves,Bool.not_eq_true',← Bool.not_eq_true] 
  rw [hh]; simp only [delta_eval,not_exists,not_and,not_lt,sub_nonneg]

end TernaryCriticalDirection
