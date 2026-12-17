import TernaryCriticalDirection

/-! Rational directions of mixed sign give finite integer fibers. A smallest
minimizing parameter is either on a boundary slab or has consecutive slopes
of strictly opposite weak/strict signs. -/
namespace TernaryMixedFibers
open CubicPolyhedra RationalProjection IntegerLineOptimizer TernarySlices CubicDifferences
open TernaryLineDescent TernaryCriticalDirection

def mixed (v : Point 3) := (∃ i,0<v i) ∧ (∃ i,v i<0)

theorem fiber_bound {x v : Point 3} (hv : mixed v) (t : ℤ) (ht : nonneg (line x v t)) :
    -(QuadraticEndpointDescent.radius x:ℤ) ≤ t ∧ t ≤ QuadraticEndpointDescent.radius x := by
  by_cases hp : 0 ≤ t
  · have h : nonneg (line x v (t.toNat:ℤ)) := by simpa [Int.toNat_of_nonneg hp] using ht
    have hb := QuadraticEndpointDescent.step_bound hv.2 h
    omega
  · have he : line x (-v) ((-t).toNat:ℤ)=line x v t := by
      funext i; simp [line,Int.toNat_of_nonneg (show 0 ≤ -t by omega)]
    have hv' : ∃ i,(-v) i<0 := by simpa using hv.1
    have hb := QuadraticEndpointDescent.step_bound hv' (he ▸ ht)
    omega

theorem fiber_min (f : Objective 3) {x v : Point 3} (hx : nonneg x) (hv : mixed v) :
    ∃ t : ℤ,nonneg (line x v t) ∧ evaluate f (line x v t) ≤ evaluate f x ∧
      (∀ u,nonneg (line x v u) → evaluate f (line x v t) ≤ evaluate f (line x v u)) ∧
      (∀ u,u<t → nonneg (line x v u) → evaluate f (line x v t)<evaluate f (line x v u)) := by
  classical
  let R : ℤ := QuadraticEndpointDescent.radius x
  let S := (Finset.Icc (-R) R).filter (fun u => nonneg (line x v u))
  have hs (t) : t∈S ↔ nonneg (line x v t) := by
    simp only [S,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨And.right,fun h => ⟨fiber_bound hv _ h,h⟩⟩
  have hzero : 0∈S := (hs _).2 (by simpa using hx)
  let F (t : ℤ) := evaluate f (line x v t)
  obtain ⟨g,hg,hmin⟩ := S.exists_min_image F ⟨0,hzero⟩
  let T := S.filter (fun u => F u=F g)
  have hT : T.Nonempty := ⟨g,Finset.mem_filter.mpr ⟨hg,rfl⟩⟩
  let t := T.min' hT
  have ht := Finset.mem_filter.mp (T.min'_mem hT)
  have hall (u) (hu : nonneg (line x v u)) : F t ≤ F u := ht.2 ▸ hmin u ((hs u).2 hu)
  refine ⟨t,(hs _).1 ht.1,by simpa [F] using (ht.2 ▸ hmin 0 hzero : F t ≤ F 0),hall,?_⟩
  intro u hu hfeas
  apply lt_of_le_of_ne (hall u hfeas)
  intro he
  have hmem : u∈T := Finset.mem_filter.mpr ⟨(hs _).2 hfeas,he.symm.trans ht.2⟩
  exact (not_lt_of_ge (T.min'_le u hmem)) hu

theorem neighbors {y v : Point 3} (hy : nonneg y) (h : ¬Covered (faces v) y) :
    nonneg (y-v) ∧ nonneg (y+v) := by
  have hb (i) : |v i| ≤ y i := by
    by_contra! hh; exact h ((faces_spec ..).2 ⟨hy,i,by simpa only [Int.natCast_natAbs] using hh⟩)
  constructor <;> intro i
  · exact sub_nonneg.mpr ((le_abs_self _).trans (hb i))
  · have := (neg_le_abs (v i)).trans (hb i)
    change 0 ≤ y i+v i; omega

theorem inner_or_face (f : Objective 3) {x v : Point 3} (hx : nonneg x) (hv : mixed v) :
    ∃ y,nonneg y ∧ evaluate f y ≤ evaluate f x ∧
      (Covered (faces v) y ∨ (0 ≤ evaluate (delta f v) y ∧ evaluate (delta f v) (y-v)<0)) := by
  obtain ⟨t,hy,hle,hmin,hstrict⟩ := fiber_min f hx hv
  let y := line x v t
  refine ⟨y,hy,hle,?_⟩
  by_cases h : Covered (faces v) y
  · exact Or.inl h
  have nb := neighbors hy h
  have hplus : line x v (t+1)=y+v := by ext i; simp [y,line]; ring
  have hminus : line x v (t-1)=y-v := by ext i; simp [y,line]; ring
  have hu := hmin (t+1) (hplus ▸ nb.2)
  have hd := hstrict (t-1) (by omega) (hminus ▸ nb.1)
  change evaluate f y ≤ _ at hu
  change evaluate f y < _ at hd
  rw [hplus] at hu
  rw [hminus] at hd
  exact Or.inr ⟨by rw [delta_eval]; linarith,by rw [delta_eval,sub_add_cancel]; linarith⟩

theorem flat_correct (f : Objective 3) {v : Point 3} (hv : mixed v)
    (hf : ∀ x,evaluate (delta (delta f v) v) x ≤ 0) :
    Correct (evaluate f) nonneg (unionSolve f (faces v)) := by
  apply BinaryQuadraticMinimum.dominated (union_correct f _ (faces_rank _)) (fun x hx => ((faces_spec ..).1 hx).1)
  intro x hx
  obtain ⟨y,_,hy,hb|⟨h₁,h₂⟩⟩ := inner_or_face f hx hv
  · exact ⟨y,hb,hy⟩
  · have he := hf (y-v)
    rw [delta_eval,sub_add_cancel] at he
    linarith

def affineSolve (f : Objective 3) (v : Point 3) (a : Fin 3 → ℚ) (b : ℚ) : Answer (Point 3) :=
  let c := dot a (rational v)
  if c ≤ 0 then unionSolve f (faces v)
  else unionSolve f (slab a (-b) (c-b) (orthant 3)::faces v)

set_option maxHeartbeats 1200000 in
theorem affine_correct (f : Objective 3) {v : Point 3} (hv : mixed v) (a : Fin 3 → ℚ) (b : ℚ)
    (h : ∀ x,evaluate (delta f v) x=b+dot a (rational x)) :
    Correct (evaluate f) nonneg (affineSolve f v a b) := by
  let c := dot a (rational v)
  have rule (x : Point 3) : evaluate (delta (delta f v) v) x=c := by
    rw [delta_eval,h,h]
    simp [c,dot,rational,mul_add,Finset.sum_add_distrib]
  by_cases hc : c ≤ 0
  · simpa only [affineSolve,show dot a (rational v)=c from rfl,if_pos hc] using
      flat_correct f hv (fun x => (rule x).le.trans hc)
  have ha : a≠0 := by rintro rfl; simp [c,dot] at hc
  let S := slab a (-b) (c-b) (orthant 3)
  have hr : ∀ A∈S::faces v,OneRecessionDirection.rank A≤2 := by
    intro A hA
    rcases List.mem_cons.mp hA with rfl|hh
    · exact slab_rank a ha _ _ _
    · exact faces_rank v A hh
  simp only [affineSolve,show dot a (rational v)=c from rfl,if_neg hc]
  apply BinaryQuadraticMinimum.dominated (union_correct f _ hr)
  · rintro x ⟨A,hA,hx⟩
    rcases List.mem_cons.mp hA with rfl|hh
    · exact (orthant_spec _).1 ((slab_spec ..).1 hx).2
    · exact ((faces_spec ..).1 ⟨_,hh,hx⟩).1
  · intro x hx
    obtain ⟨y,hpos,hy,hb|⟨h₁,h₂⟩⟩ := inner_or_face f hx hv
    · obtain ⟨A,ha,hh⟩ := hb; exact ⟨y,⟨_,List.mem_cons_of_mem _ ha,hh⟩,hy⟩
    · have he := rule (y-v)
      rw [delta_eval,sub_add_cancel] at he
      rw [h y] at he h₁
      exact ⟨y,⟨S,List.mem_cons_self,(slab_spec ..).2 ⟨⟨by linarith,by linarith⟩,(orthant_spec y).2 hpos⟩⟩,hy⟩

def along (f : Objective 3) (v : Point 3) : Option (Answer (Point 3)) :=
  if (∃ i,0<v i) ∧ (∃ i,v i<0) then
    let g := delta f v
    if affineTest g then some (affineSolve f v (linearCoeff g) (constantCoeff g))
    else if constantTest (delta g v) && decide (constantCoeff (delta g v) ≤ 0) then some (unionSolve f (faces v)) else none
  else TernaryCriticalDirection.along f v

theorem along_sound (f : Objective 3) (v : Point 3) {a} (ha : along f v = some a) :
    Correct (evaluate f) nonneg a := by
  unfold along at ha
  split at ha
  · rename_i hv
    dsimp only at ha
    split at ha
    · cases ha; exact affine_correct f hv _ _ (affine_spec _ ‹_›)
    split at ha
    · rename_i hc
      obtain ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp hc
      cases ha; exact flat_correct f hv (fun x => (constant_spec _ hc x).le.trans (of_decide_eq_true hl))
    · cases ha
  · exact TernaryCriticalDirection.along_sound _ _ ha

end TernaryMixedFibers
