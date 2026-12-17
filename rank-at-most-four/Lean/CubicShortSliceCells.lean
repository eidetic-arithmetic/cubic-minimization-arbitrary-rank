import CubicSmallFeasibleCells
import CubicOccupiedSlab
namespace CubicShortSliceCells
open CubicPolyhedra RationalProjection OneRecessionDirection IntegerMonoidCover CubicSmallFeasibleCells CubicMinorVertices TernarySlices
variable {n : ℕ}

def width (B : ℕ) := 30*(B+2)+18

theorem packed_row (a : Point n) (h : ℤ) (B : ℕ) (sz : ∀ i,|a i|≤(2:ℤ)^B) (v : |h|≤(2:ℤ)^B) :
    payload (packed (⟨rational a,(h:ℚ)⟩ : Inequality n))≤(n+1)*(B+2) := by
  have field (z : ℤ) (b : |z|≤(2:ℤ)^B) : (z:ℚ).num.natAbs.size+(z:ℚ).den.size≤B+2 := by
    have c : z.natAbs≤2^B := by rw [←Int.natCast_natAbs] at b; exact_mod_cast b
    have p : z.natAbs.size≤B+1 := Nat.size_le.mpr (c.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self B)))
    simpa using Nat.add_le_add_right p 1
  apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin (n+1) => B+2) (fun i _ => ?_)).trans_eq (by simp)
  refine Fin.cases ?_ (fun j => ?_) i
  · change (-(h:ℚ)).num.natAbs.size+(-(h:ℚ)).den.size≤_
    simpa only [Int.cast_neg,abs_neg] using field (-h) (by simpa using v)
  · exact field _ (sz j)

theorem budget (a : Point n) (h : ℤ) (B : ℕ) (k : n≤4) (sz : ∀ i,|a i|≤(2:ℤ)^B) (v : |h|≤(2:ℤ)^B) :
    rowBudget (slab (rational a) h h (orthant n))≤30*(B+2) := by
  have size (r : Inequality n) (hr : r∈slab (rational a) h h (orthant n)) : payload (packed r)≤(n+1)*(B+2) := by
    rcases List.mem_cons.mp hr with rfl|hr
    · exact packed_row _ _ _ sz v
    rcases List.mem_cons.mp hr with rfl|hr
    · simpa [rational,Int.cast_neg] using packed_row (-a) (-h) B (fun j => by simpa using sz j) (by simpa using v)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      let w : Point n := fun j => if j=i then -1 else 0
      have e : -(axis i)=rational w := by ext j; by_cases p : j=i <;> simp [w,rational,axis,p]
      rw [e]
      exact packed_row w 0 B (fun j => by by_cases p : j=i <;> simp [w,p,one_le_pow₀ (by decide : (1:ℤ)≤2)]) (by simp)
  let rs := slab (rational a) h h (orthant n)
  have sum : rowBudget rs≤rs.length*((n+1)*(B+2)) := by
    have aux (l : List (Inequality n)) (H : ∀ t∈l,payload (packed t)≤(n+1)*(B+2)) :
        rowBudget l≤l.length*((n+1)*(B+2)) := by
      induction l with
      | nil => simp [rowBudget]
      | cons x xs ih =>
        have p := H x List.mem_cons_self
        have q := ih (fun t ht => H t (List.mem_cons_of_mem _ ht))
        change payload (packed x)+rowBudget xs≤(xs.length+1)*((n+1)*(B+2))
        rw [Nat.add_mul,one_mul,add_comm (xs.length*_)]; exact Nat.add_le_add p q
    exact aux rs size
  have len : rs.length=n+2 := by simp [rs,slab,orthant]
  rw [len,←Nat.mul_assoc] at sum
  exact sum.trans (Nat.mul_le_mul_right _ (by nlinarith : (n+2)*(n+1)≤30))

theorem extract (a : Point n) (h : ℤ) (B : ℕ) (k : n≤4) (nz : a≠0)
    (sz : ∀ i,|a i|≤(2:ℤ)^B) (v : |h|≤(2:ℤ)^B)
    (y : Point n) (ok : inPoly (slab (rational a) h h (orthant n)) (rational y)) :
    ∃ b : Cell n,b.contains y ∧ b.rays.length<n ∧ nonneg b.anchor ∧
      (∀ v∈b.rays,nonneg v) ∧ (∀ i,|b.anchor i|≤(2:ℤ)^width B) ∧ ∀ w∈b.rays,∀ i,|w i|≤(2:ℤ)^width B := by
  let A := slab (rational a) h h (orthant n)
  have rn : rational a≠0 := by intro e; apply nz; funext i; have h : (a i:ℚ)=0 := congrFun e i; exact_mod_cast h
  obtain ⟨b,hit,anc,dir,count,ab,rb⟩ := small_cell A y ok
  have rank := CubicFiberReduction.slab_drop (rational a) rn h h (orthant n)
  have cost := budget a h B k sz v
  have nh : (n+1).size≤3 := Nat.size_le.mpr (by omega)
  have h0 : height (n+1) (rowBudget A)≤30*(B+2)+15 := by
    unfold height; dsimp [A]; have l := Nat.mul_le_mul nh (show n+1≤5 by omega); omega
  have high := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) h0
  refine ⟨b,hit,count.trans_lt rank,(orthant_spec _).mp ((slab_spec ..).mp anc).2,fun w hw i => ?_,fun i => ?_,fun w hw i => ?_⟩
  · have hh := dir w hw ⟨-(axis i),0⟩ (by simp [A,slab,orthant])
    change dot (-(axis i)) (rational w)≤0 at hh
    rw [neg_dot,axis_eval,neg_nonpos] at hh; change 0≤(w i:ℚ) at hh; exact_mod_cast hh
  · apply (ab i).trans
    have size : ((n+1:ℕ):ℤ)≤8 := by exact_mod_cast (show n+1≤8 by omega)
    apply (mul_le_mul size high (by positivity) (by decide)).trans_eq
    rw [width,show 30*(B+2)+18=(30*(B+2)+15)+3 by omega,pow_add]; ring
  · exact (rb w hw i).trans (pow_le_pow_right₀ (by decide) (h0.trans (by unfold width; omega)))

end CubicShortSliceCells
