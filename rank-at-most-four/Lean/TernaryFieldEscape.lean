import TernaryAffineDescent

/-! Integral affine orbits with uniformly decreasing values on a translated
orthant. A successful rational test proves unboundedness of the input cubic. -/
namespace TernaryFieldEscape
open CubicPolyhedra IntegerLineOptimizer RationalProjection TernarySlices TernaryUnitDescent TernaryAffineDescent
open IntegerPolyhedronFeasibility

def guard (f : Objective 3) (B : Rows) (s : Point 3) (q : ℚ) (r : Weights) (z : Point 3) : Prop :=
  changes f B s q r=true ∧ (∀ i j,0≤B i j) ∧ (∀ i,0≤r i) ∧
    (∀ i,0≤z i) ∧ (∀ i,z i≤ image B s z i) ∧ q-dot r (rational z)≤-1

instance (f : Objective 3) (B : Rows) (s : Point 3) (q : ℚ) (r : Weights) (z : Point 3) :
    Decidable (guard f B s q r z) := by unfold guard; infer_instance

theorem image_mono (B : Rows) (s : Point 3) (hb : ∀ i j,0≤B i j) {x y : Point 3}
    (h : ∀ i,x i≤y i) : ∀ i,image B s x i≤ image B s y i := by
  intro i; apply add_le_add_left; apply Finset.sum_le_sum
  intro j _; exact mul_le_mul_of_nonneg_left (h j) (hb i j)

theorem dot_mono (r : Weights) (hr : ∀ i,0≤r i) {x y : Point 3} (h : ∀ i,x i≤y i) :
    dot r (rational x)≤dot r (rational y) := by
  apply Finset.sum_le_sum; intro i _
  apply mul_le_mul_of_nonneg_left _ (hr i); change (x i:ℚ)≤(y i:ℚ); exact_mod_cast h i

theorem unbounded {f : Objective 3} {B s q r z} (h : guard f B s q r z) :
    Correct (evaluate f) nonneg (.unbounded : Answer (Point 3)) := by
  obtain ⟨hi,hB,hr,hz,hm,hd⟩ := h
  let x : ℕ → Point 3 := fun n => (image B s)^[n] z
  have step (n : ℕ) : x (n+1)=image B s (x n) := Function.iterate_succ_apply' .. 
  have hseq (n : ℕ) : (∀ i,z i≤x n i) ∧ evaluate f (x n)≤evaluate f z-(n:ℚ) := by
    induction n with
    | zero => simp [x]
    | succ n ih =>
      rw [step]
      have hn : nonneg (x n) := fun i => (hz i).trans (ih.1 i)
      have hq := dot_mono r hr ih.1
      exact ⟨fun i => (hm i).trans (image_mono B s hB ih.1 i),
        by rw [changes_sound hi hn]; push_cast; linarith [ih.2]⟩
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt (evaluate f z-b)
  exact ⟨x n,fun i => (hz i).trans ((hseq n).1 i),by linarith [(hseq n).2]⟩

/-- Positive integer matrix entries and positive linear decrease imply a
translated invariant orthant. Its cutoff need not be supplied. -/
theorem exists_base {f : Objective 3} {B s q r} (hi : changes f B s q r=true)
    (hB : ∀ i j,0<B i j) (hr : ∀ i,0<r i) : ∃ z,guard f B s q r z := by
  let L : ℕ := ∑ i,(s i).natAbs
  obtain ⟨n,hn⟩ := exists_nat_gt ((q+1)/r 0)
  let N := max L n
  let z : Point 3 := fun _ => N
  have hN : (n:ℚ)≤N := by exact_mod_cast le_max_right L n
  have hL (i : Fin 3) : (s i).natAbs≤N :=
    (Finset.single_le_sum (fun (j : Fin 3) _ => Nat.zero_le (s j).natAbs) (Finset.mem_univ i)).trans (le_max_left L n)
  have hrow (i : Fin 3) : 3*(N:ℤ)≤sumZ (B i) z := by
    have ht (j : Fin 3) : (N:ℤ)≤B i j*(N:ℤ) := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right (show (1:ℤ)≤B i j from hB i j) (Int.natCast_nonneg N))
    simp only [sumZ,z,Fin.sum_univ_three]; linarith only [ht 0,ht 1,ht 2]
  refine ⟨z,hi,fun i j => (hB i j).le,fun i => (hr i).le,fun _ => Int.natCast_nonneg _,?_,?_⟩
  · intro i
    have hh : -(N:ℤ)≤s i := by have := hL i; omega
    change (N:ℤ)≤s i+sumZ (B i) z; linarith only [hh,hrow i,Int.natCast_nonneg N]
  · have hq := (div_lt_iff₀ (hr 0)).1 (lt_of_lt_of_le hn hN)
    have h1 : 0≤r 1*(N:ℚ) := mul_nonneg (hr 1).le (Nat.cast_nonneg _)
    have h2 : 0≤r 2*(N:ℚ) := mul_nonneg (hr 2).le (Nat.cast_nonneg _)
    simp only [dot,z,rational,Int.cast_natCast,Fin.sum_univ_three]
    linarith only [hq,h1,h2,mul_comm (N:ℚ) (r 0)]

end TernaryFieldEscape
