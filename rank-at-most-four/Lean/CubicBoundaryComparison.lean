import CubicSurfaceOrthant
import CubicStationaryContact

namespace CubicBoundaryComparison
open CubicPolyhedra CubicSingularJoins CubicStationaryContact
open TernarySlices RationalProjection IntegerLineOptimizer
variable {n : ℕ}
abbrev Space (n : ℕ) := Fin (n+1) → ℝ
noncomputable section

def lin (f : Objective (n+1)) (u : Space n) :=
  (f.map fun p => (p.1:ℝ)*(match p.2 with | .linear i => u i | _ => 0)).sum

theorem expansion_at (f : Objective (n+1)) (d u : Space n) (t r : ℝ) (sd : singular f d) :
    eval f (fun i => t*d i+r*u i) = eval f (fun i => t*d i) +
    r^3*cubic f castQ u + t*r^2*polar f castQ u d +
    t*r*dq f d u + r^2*CubicSecondOrder.quad f u + r*lin f u := by
  have general : eval f (fun i => t*d i+r*u i) = eval f (fun i => t*d i) +
      r^3*cubic f castQ u + t*r^2*polar f castQ u d + t^2*r*polar f castQ d u +
      t*r*dq f d u + r^2*CubicSecondOrder.quad f u + r*lin f u := by
    clear sd
    induction f with
    | nil => simp [eval,cubic,tri,polar,dq,CubicSecondOrder.quad,lin]
    | cons p ps ih =>
      obtain ⟨b,m⟩ := p
      unfold eval cubic polar tri dq CubicSecondOrder.quad lin at ih ⊢
      cases m <;> simp only [List.map_cons,List.sum_cons,mon,atom,dqMon,CubicSecondOrder.monQ,castQ] at ih ⊢ <;>
        linear_combination ih
  simpa only [sd u,mul_zero,add_zero] using general

/-- Subtract only along coordinates in the positive support of the ray. -/
theorem split_support (x d : Space n) (hx : ∀ i,0≤x i) (hd : ∀ i,0≤d i)
    (nz : ∃ i,0<d i) : ∃ t : ℝ, 0≤t ∧ ∃ v : Space n,(∀ i,0≤v i) ∧
      (∃ j,0<d j ∧ v j=0) ∧ ∀ i,x i=t*d i+v i := by
  classical
  let S := Finset.univ.filter fun i => 0<d i
  have mem (i) : i∈S ↔ 0<d i := by simp [S]
  obtain ⟨z,hz⟩ := nz
  obtain ⟨j,jm,hj⟩ := S.exists_min_image (fun i => x i/d i) ⟨z,(mem z).mpr hz⟩
  have dj := (mem j).mp jm
  let t := x j/d j
  refine ⟨t,div_nonneg (hx _) dj.le,fun i => x i-t*d i,fun i => ?_,
    ⟨j,dj,by simp [t,dj.ne']⟩,fun _ => by ring⟩
  by_cases di : 0<d i
  · exact sub_nonneg.mpr ((le_div_iff₀ di).mp (hj i ((mem i).mpr di)))
  · simpa [le_antisymm (le_of_not_gt di) (hd i)] using hx i

theorem split_to_face (x d : Space n) (hx : ∀ i,0≤x i) (hd : ∀ i,0<d i) :
    ∃ t : ℝ, 0≤t ∧ ∃ v : Space n,(∀ i,0≤v i) ∧ (∃ i,v i=0) ∧
      ∀ i,x i=t*d i+v i := by
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (fun i => x i/d i) Finset.univ_nonempty
  let t := x j/d j
  refine ⟨t,div_nonneg (hx _) (hd _).le,fun i => x i-t*d i,fun i => ?_,⟨j,?_⟩,fun _ => by ring⟩
  · exact sub_nonneg.mpr ((le_div_iff₀ (hd i)).mp (hj i (Finset.mem_univ i)))
  · simp [t,(hd j).ne']

def boundaryUnit (n : ℕ) : Set (Space n) :=
  {u | ‖u‖=1 ∧ (∀ i,0≤u i) ∧ ∃ i,u i=0}

private theorem unit_compact : IsCompact (boundaryUnit n) := by
  have hc : IsClosed {u : Space n | ∃ i,u i=0} := by
    have h := isClosed_iUnion_of_finite (fun i : Fin (n+1) => isClosed_eq (continuous_apply i) (continuous_const (y:=(0:ℝ))))
    simpa only [← Set.setOf_exists] using h
  have hi : IsClosed {u : Space n | ∀ i,0≤u i} := by
    have h := isClosed_iInter (fun i : Fin (n+1) => isClosed_le (continuous_const (y:=(0:ℝ))) (continuous_apply i))
    simpa only [← Set.setOf_forall] using h
  have hs := (isCompact_sphere (0 : Space n) 1).inter_right (hi.inter hc)
  simpa [boundaryUnit,Metric.sphere,dist_zero_right,Set.inter_def] using hs

private theorem cont_polar (f : Objective (n+1)) (d : Space n) :
    Continuous (fun u => polar f castQ u d) := by
  unfold polar tri
  induction f with
  | nil => simp; exact continuous_const
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons] at *
    have eq (u : Space n) : castQ p.1*atom d u u p.2+((ps.map fun a => castQ a.1*atom d u u a.2).sum) +
        (castQ p.1*atom u d u p.2+((ps.map fun a => castQ a.1*atom u d u a.2).sum))+
        (castQ p.1*atom u u d p.2+((ps.map fun a => castQ a.1*atom u u d a.2).sum)) =
        castQ p.1*(atom d u u p.2+atom u d u p.2+atom u u d p.2)+polar ps castQ u d := by unfold polar tri; ring
    simp_rw [eq]
    apply Continuous.add _ ih
    cases e : p.2 <;> simp [atom] <;> fun_prop

theorem curvature_margin (f : Objective (n+1)) (d : Space n)
    (pos : ∀ u∈boundaryUnit n,0<polar f castQ u d) :
    ∃ c : ℝ,0<c ∧ ∀ u∈boundaryUnit n,c≤polar f castQ u d := by
  by_cases ne : (boundaryUnit n).Nonempty
  · obtain ⟨u,hu,hm⟩ := unit_compact.exists_isMinOn ne (cont_polar f d).continuousOn
    exact ⟨_,pos u hu,fun v hv => hm hv⟩
  · exact ⟨1,zero_lt_one,fun u hu => (ne ⟨u,hu⟩).elim⟩

private theorem compact_bound (g : Space n → ℝ) (hg : Continuous g) :
    ∃ K : ℝ, 0≤K ∧ ∀ u : Space n,‖u‖≤1 → |g u|≤K := by
  obtain ⟨u,hu,hm⟩ := (isCompact_closedBall (0 : Space n) 1).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩ hg.abs.continuousOn
  exact ⟨_,abs_nonneg _,fun v hv => hm (by simpa using hv : v∈Metric.closedBall 0 1)⟩

theorem coefficient_bound (f : Objective (n+1)) (d : Space n) :
    ∃ K : ℝ,1≤K ∧ ∀ u : Space n,‖u‖≤1 →
    |cubic f castQ u|≤K ∧ |polar f castQ u d|≤K ∧ |dq f d u|≤K ∧
    |CubicSecondOrder.quad f u|≤K ∧ |lin f u|≤K := by
  have cc : Continuous (fun u : Space n => cubic f castQ u) := by
    induction f with
    | nil => exact continuous_const
    | cons p ps ih =>
      change Continuous (fun u => castQ p.1*atom u u u p.2+cubic ps castQ u)
      apply Continuous.add _ ih
      cases e : p.2 <;> simp [atom] <;> fun_prop
  have cq : Continuous (dq f d) := by
    clear cc
    induction f with
    | nil => exact continuous_const
    | cons p ps ih =>
      change Continuous (fun u => (p.1:ℝ)*dqMon d u p.2+dq ps d u)
      apply Continuous.add _ ih
      cases e : p.2 <;> simp [dqMon] <;> fun_prop
  have cl : Continuous (lin f) := by
    clear cc cq
    induction f with
    | nil => exact continuous_const
    | cons p ps ih =>
      obtain ⟨b,m⟩ := p
      cases m <;> first | exact (continuous_const.mul (continuous_apply _)).add ih | exact (continuous_const (y := (b:ℝ)*0)).add ih
  obtain ⟨a,ha,A⟩ := compact_bound _ cc
  obtain ⟨b,hb,B⟩ := compact_bound _ (cont_polar f d)
  obtain ⟨c,hc,C⟩ := compact_bound _ cq
  obtain ⟨e,he,E⟩ := compact_bound _ (CubicSecondOrder.quad_cont f)
  obtain ⟨g,hg,G⟩ := compact_bound _ cl
  refine ⟨1+a+b+c+e+g,by linarith,fun u hu => ?_⟩
  exact ⟨(A u hu).trans (by linarith),(B u hu).trans (by linarith),(C u hu).trans (by linarith),
    (E u hu).trans (by linarith),(G u hu).trans (by linarith)⟩
private theorem absorb {K c t r : ℝ} (hK : 1≤K) (ht : 1≤t) (hr : 1≤r)
    (bt : 8*K≤c*t) (br : 8*K≤c*r) :
    K*(t*r+r^2+r+2*t+3) ≤ c*t*r^2 := by
  have tr : t≤t*r := by nlinarith [mul_nonneg (by linarith : 0≤t) (sub_nonneg.mpr hr)]
  have rr : r≤t*r := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0≤r)]
  have h : t*r+r^2+r+2*t+3≤7*(t*r)+r^2 := by linarith
  have a := mul_le_mul_of_nonneg_right br (show 0≤t*r by positivity)
  have b := mul_le_mul_of_nonneg_right bt (sq_nonneg r)
  nlinarith only [a,b,mul_le_mul_of_nonneg_left h (show 0≤K by linarith)]

def close (d : Space n) (R : ℝ) (x : Point (n+1)) :=
  ∃ t : ℝ,∀ i, |(x i:ℝ)-t*d i|≤R

theorem support_representative (f : Objective (n+1)) (d : Space n) (hd : ∀ i,0≤d i) (nz : ∃ i,0<d i)
    (sd : singular f d) (cop : ∀ v : Space n,(∀ i,0≤v i) → 0≤cubic f castQ v)
    (K c : ℝ) (hK : 1≤K) (hc : 0<c)
    (margin : ∀ u∈boundaryUnit n,(∃ j,0<d j ∧ u j=0) → c≤polar f castQ u d)
    (bound : ∀ u : Space n,‖u‖≤1 → |cubic f castQ u|≤K ∧ |polar f castQ u d|≤K ∧
      |dq f d u|≤K ∧ |CubicSecondOrder.quad f u|≤K ∧ |lin f u|≤K)
    (x : Point (n+1)) (hx : nonneg x) :
    let R := max 1 (8*K/c)
    ∃ y,nonneg y ∧ evaluate f y≤evaluate f x ∧ ((∃ i,(y i:ℝ)≤R*‖d‖) ∨ close d R y) := by
  let R := max 1 (8*K/c)
  have hR : 1≤R := le_max_left .. 
  obtain ⟨t,ht,v,hv,⟨j,dj,hj⟩,eq⟩ := split_support (fun i => (x i:ℝ)) d (fun i => by change (0:ℝ)≤(x i:ℝ); exact_mod_cast hx i) hd nz
  by_cases small : t≤R
  · refine ⟨x,hx,le_rfl,Or.inl ⟨j,?_⟩⟩
    rw [eq,hj,add_zero]
    have h := norm_le_pi_norm d j
    rw [Real.norm_eq_abs,abs_of_nonneg (hd j)] at h
    exact mul_le_mul small h (hd j) (by linarith)
  by_cases near : ‖v‖≤R
  · refine ⟨x,hx,le_rfl,Or.inr ⟨t,fun i => ?_⟩⟩
    rw [eq,add_sub_cancel_left]; exact (norm_le_pi_norm v i).trans near
  let r := ‖v‖
  have rt : R≤t := le_of_not_ge small
  have rr : R≤r := le_of_not_ge near
  have rp : 0<r := by linarith
  let u : Space n := r⁻¹ • v
  have un : ‖u‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]; exact inv_mul_cancel₀ rp.ne'
  have up (i) : 0≤u i := mul_nonneg (inv_pos.mpr rp).le (hv i)
  have ub : u∈boundaryUnit n := ⟨un,up,j,by simp [u,hj]⟩
  have ux (i) : r*u i=v i := by change r*(r⁻¹*v i)=_; field_simp
  let y : Point (n+1) := fun i => ⌊t*d i⌋
  let e : Space n := fun i => (y i:ℝ)-t*d i
  have ye (i) : |e i|≤1 := by
    have lo := Int.floor_le (t*d i)
    have hi := Int.lt_floor_add_one (t*d i)
    change |(⌊t*d i⌋:ℝ)-t*d i|≤1; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have en : ‖e‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr ye
  have ey : CubicCriticalTail.castPoint y=(fun i => t*d i+1*e i) := by ext i; simp [e,CubicCriticalTail.castPoint]
  have ex : CubicCriticalTail.castPoint x=(fun i => t*d i+r*u i) := funext (fun i => (eq i).trans (by rw [ux]))
  refine ⟨y,fun i => Int.floor_nonneg.mpr (mul_nonneg ht (hd i)),?_,Or.inr ⟨t,fun i => (ye i).trans hR⟩⟩
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [←lattice,←lattice,ey,ex,expansion_at _ _ _ _ _ sd,expansion_at _ _ _ _ _ sd]
  simp only [one_pow,mul_one,one_mul]
  obtain ⟨a,b,g,q,l⟩ := bound e en
  obtain ⟨_,_,G,Q,L⟩ := bound u un.le
  have co := mul_nonneg (pow_nonneg rp.le 3) (cop u up)
  have pc := mul_le_mul_of_nonneg_left (margin _ ub ⟨j,dj,by simp [u,hj]⟩) (show 0≤t*r^2 by positivity)
  have gd := mul_le_mul_of_nonneg_left (abs_le.mp G).1 (mul_nonneg ht rp.le)
  have qd := mul_le_mul_of_nonneg_left (abs_le.mp Q).1 (sq_nonneg r)
  have ld := mul_le_mul_of_nonneg_left (abs_le.mp L).1 rp.le
  have br := le_max_right 1 (8*K/c)
  have loss := absorb hK (hR.trans rt) (hR.trans rr)
    (by linarith [(div_le_iff₀ hc).mp (br.trans rt)] : 8*K≤c*t)
    (by linarith [(div_le_iff₀ hc).mp (br.trans rr)] : 8*K≤c*r)
  nlinarith only [co,pc,gd,qd,ld,loss,(abs_le.mp a).2,(abs_le.mp q).2,(abs_le.mp l).2,
    mul_le_mul_of_nonneg_left (abs_le.mp b).2 ht,mul_le_mul_of_nonneg_left (abs_le.mp g).2 ht]

theorem representative (f : Objective (n+1)) (d : Space n) (hd : ∀ i,0<d i)
    (sd : singular f d) (cop : ∀ v : Space n,(∀ i,0≤v i) → 0≤cubic f castQ v)
    (K c : ℝ) (hK : 1≤K) (hc : 0<c)
    (margin : ∀ u∈boundaryUnit n,c≤polar f castQ u d)
    (bound : ∀ u : Space n,‖u‖≤1 → |cubic f castQ u|≤K ∧ |polar f castQ u d|≤K ∧
      |dq f d u|≤K ∧ |CubicSecondOrder.quad f u|≤K ∧ |lin f u|≤K)
    (x : Point (n+1)) (hx : nonneg x) :
    let R := max 1 (8*K/c)
    ∃ y,nonneg y ∧ evaluate f y≤evaluate f x ∧ ((∃ i,(y i:ℝ)≤R*‖d‖) ∨ close d R y) := by
  exact support_representative f d (fun i => (hd i).le) ⟨0,hd 0⟩ sd cop K c hK hc
    (fun u hu _ => margin u hu) bound x hx


open CubicFiberReduction in
def domains (a : Point 4) (B W : ℕ) : List (HPoly 4) :=
  slab (rational a) (-(W:ℚ)) W (orthant 4) :: faces (fun _ => (B+1:ℕ))

end
def solve (f : Objective 4) (a : Point 4) (B W : ℕ) :=
  CubicFiberReduction.onUnion RankThreeMinimum.solve f (domains a B W)

noncomputable section
attribute [local irreducible] RankThreeMinimum.solve
private theorem close_normal (a : Point (n+1)) (d : Space n)
    (ad : ∑ i,(a i:ℝ)*d i=0) {R : ℝ} (x : Point (n+1)) (h : close d R x) :
    |(dot (rational a) (rational x):ℝ)|≤R*∑ i,|(a i:ℝ)| := by
  obtain ⟨t,ht⟩ := h
  have he : (dot (rational a) (rational x):ℝ) = ∑ i,(a i:ℝ)*((x i:ℝ)-t*d i) := by
    simp only [dot,rational,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,mul_sub,Finset.sum_sub_distrib]
    have hz : ∑ i,(a i:ℝ)*(t*d i)=0 := by
      simpa [Finset.mul_sum,mul_left_comm] using congrArg (t*·) ad
    rw [hz,sub_zero]
  rw [he,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,mul_comm R]; exact mul_le_mul_of_nonneg_left (ht i) (abs_nonneg _)

theorem solve_widths (f : Objective 4) (d : Space 3) (hd : ∀ i,0<d i)
    (sd : singular f d) (cop : ∀ v : Space 3,(∀ i,0≤v i) → 0≤cubic f castQ v)
    (K c : ℝ) (hK : 1≤K) (hc : 0<c)
    (margin : ∀ u∈boundaryUnit 3,c≤polar f castQ u d)
    (bound : ∀ u : Space 3,‖u‖≤1 → |cubic f castQ u|≤K ∧ |polar f castQ u d|≤K ∧
      |dq f d u|≤K ∧ |CubicSecondOrder.quad f u|≤K ∧ |lin f u|≤K)
    (a : Point 4) (ha : a≠0) (ad : ∑ i,(a i:ℝ)*d i=0) (B W : ℕ)
    (hb : max 1 (8*K/c)*‖d‖≤B) (hw : max 1 (8*K/c)*(∑ i,|(a i:ℝ)|)≤W) :
    Correct (evaluate f) nonneg (solve f a B W) := by
  have an : rational a≠0 := by
    intro eq; apply ha; ext i
    have h := congrFun eq i
    change (a i:ℚ)=0 at h
    exact_mod_cast h
  have small : ∀ A∈domains a B W,OneRecessionDirection.rank A<4 := by
    intro A hm; rcases List.mem_cons.mp hm with rfl|h
    · exact CubicFiberReduction.slab_drop _ an _ _ _
    · exact CubicFiberReduction.faces_drop _ _ h
  apply BinaryQuadraticMinimum.dominated (CubicFiberReduction.onUnion_correct RankThreeMinimum.solve f
    (fun A h => RankThreeMinimum.solve_correct _ _ (by omega)) _ small)
  · rintro y ⟨A,hm,hy⟩
    rcases List.mem_cons.mp hm with rfl|hh
    · exact (orthant_spec _).1 ((slab_spec ..).1 hy).2
    · exact ((faces_spec ..).1 ⟨_,hh,hy⟩).1
  intro x hx
  obtain ⟨y,hy,le,side|tube⟩ := representative f d hd sd cop K c hK hc margin bound x hx
  · obtain ⟨i,hi⟩ := side
    have yi : y i≤(B:ℤ) := by exact_mod_cast hi.trans hb
    have cov : Covered (faces (fun _ : Fin 4 => ((B+1:ℕ):ℤ))) y :=
      (faces_spec ..).2 ⟨hy,i,by simpa only [Int.natAbs_natCast, Nat.cast_add, Nat.cast_one] using (show y i < (B:ℤ)+1 by omega)⟩
    obtain ⟨S,hm,hs⟩ := cov
    exact ⟨y,⟨S,List.mem_cons_of_mem _ hm,hs⟩,le⟩
  · have h := abs_le.mp ((close_normal _ _ ad _ tube).trans hw)
    refine ⟨y,⟨_,List.mem_cons_self,(slab_spec ..).2 ⟨⟨?_,?_⟩,(orthant_spec _).2 hy⟩⟩,le⟩
    · exact_mod_cast h.1
    · exact_mod_cast h.2

/-- A missing coordinate on the axis bounds that same coordinate on the entire
tube. Thus coordinate slabs alone suffice even when the ray is irrational. -/
theorem facet_widths (f : Objective 4) (d : Space 3) (hd : ∀ i,0≤d i)
    (nz : ∃ i,0<d i) (face : ∃ j,d j=0) (sd : singular f d)
    (cop : ∀ v : Space 3,(∀ i,0≤v i) → 0≤cubic f castQ v)
    (K c : ℝ) (hK : 1≤K) (hc : 0<c)
    (margin : ∀ u∈boundaryUnit 3,(∃ j,0<d j ∧ u j=0) → c≤polar f castQ u d)
    (bd : ∀ u : Space 3,‖u‖≤1 → |cubic f castQ u|≤K ∧ |polar f castQ u d|≤K ∧
      |dq f d u|≤K ∧ |CubicSecondOrder.quad f u|≤K ∧ |lin f u|≤K)
    (B : ℕ) (hb : max 1 (8*K/c)*max 1 ‖d‖≤B) :
    Correct (evaluate f) nonneg (CubicFiberReduction.onUnion RankThreeMinimum.solve f
      (faces (fun _ : Fin 4 => ((B+1:ℕ):ℤ)))) := by
  open CubicFiberReduction in
    apply BinaryQuadraticMinimum.dominated (onUnion_correct RankThreeMinimum.solve f
      (fun A h => RankThreeMinimum.solve_correct _ _ (by omega)) _
      (fun A h => faces_drop _ A h))
  · intro y h; exact ((faces_spec ..).mp h).1
  intro x hx
  obtain ⟨y,hy,le,h⟩ := support_representative f d hd nz sd cop K c hK hc margin bd x hx
  let R := max 1 (8*K/c)
  have rn : 0≤R := zero_le_one.trans (le_max_left ..)
  have side : ∃ i,(y i:ℝ)≤B := by
    rcases h with ⟨i,hi⟩|⟨t,ht⟩
    · exact ⟨i,hi.trans ((mul_le_mul_of_nonneg_left (le_max_right 1 ‖d‖) rn).trans hb)⟩
    · obtain ⟨j,hj⟩ := face
      have s : |(y j:ℝ)|≤R := by simpa only [hj,mul_zero,sub_zero] using ht j
      exact ⟨j,((le_abs_self _).trans s).trans ((le_mul_of_one_le_right rn (le_max_left 1 ‖d‖)).trans hb)⟩
  obtain ⟨j,hj⟩ := side
  have yi : y j≤(B:ℤ) := by exact_mod_cast hj
  exact ⟨y,(faces_spec ..).mpr ⟨hy,j,
    by simpa only [Int.natAbs_natCast,Nat.cast_add,Nat.cast_one] using (show y j<(B:ℤ)+1 by omega)⟩,le⟩

theorem support_margin (f : Objective 4) (d : Space 3)
    (ord : ∀ u,u∉Submodule.span ℝ {d} → 0<polar f castQ u d) :
    ∃ c : ℝ,0<c ∧ ∀ u∈boundaryUnit 3,(∃ j,0<d j ∧ u j=0) → c≤polar f castQ u d := by
  classical
  let S := {u : Space 3 | ∃ j,0<d j ∧ u j=0}
  have sc : IsClosed S := by
    have he : S=⋃ j : Fin 4,if 0<d j then {u : Space 3 | u j=0} else ∅ := by
      ext u; simp only [S,Set.mem_setOf_eq,Set.mem_iUnion]
      constructor
      · rintro ⟨j,hj,e⟩; exact ⟨j,by simpa [hj] using e⟩
      · rintro ⟨j,hj⟩; by_cases b : 0<d j
        · exact ⟨j,b,by simpa [b] using hj⟩
        · simp [b] at hj
    rw [he]; apply isClosed_iUnion_of_finite; intro j; split
    · exact isClosed_eq (continuous_apply j) continuous_const
    · exact isClosed_empty
  have pos (u) (hu : u∈boundaryUnit 3 ∩ S) : 0<polar f castQ u d := by
    apply ord; intro h
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨j,p,e⟩ := hu.2
    have eq : s*d j=u j := congrFun hs j
    have sz := (mul_eq_zero.mp (eq.trans e)).resolve_right p.ne'
    have hn := hu.1.1
    simp [sz] at hs; simp [←hs] at hn
  have compact := unit_compact.inter_right sc
  obtain ⟨c,hc,hm⟩ : ∃ c : ℝ,0<c ∧ ∀ u∈boundaryUnit 3 ∩ S,c≤polar f castQ u d := by
    by_cases ne : (boundaryUnit 3 ∩ S).Nonempty
    · obtain ⟨u,hu,hm⟩ := compact.exists_isMinOn ne (cont_polar f d).continuousOn
      exact ⟨_,pos u hu,fun v hv => hm hv⟩
    · exact ⟨1,zero_lt_one,fun u hu => (ne ⟨u,hu⟩).elim⟩
  exact ⟨c,hc,fun u hu h => hm u ⟨hu,h⟩⟩

theorem ordinary_facet (f : Objective 4) (d : Space 3) (hd : ∀ i,0≤d i)
    (nz : ∃ i,0<d i) (face : ∃ j,d j=0) (sd : singular f d)
    (cop : ∀ v : Space 3,(∀ i,0≤v i) → 0≤cubic f castQ v)
    (ord : ∀ u,u∉Submodule.span ℝ {d} → 0<polar f castQ u d) :
    ∃ B : ℕ,Correct (evaluate f) nonneg (CubicFiberReduction.onUnion RankThreeMinimum.solve f
      (faces (fun _ : Fin 4 => ((B+1:ℕ):ℤ)))) := by
  obtain ⟨c,hc,hm⟩ := support_margin f d ord
  obtain ⟨K,hK,hb⟩ := coefficient_bound f d
  exact ⟨_,facet_widths f d hd nz face sd cop K c hK hc hm hb _ (Nat.le_ceil _)⟩

theorem ordinary_reduction (f : Objective 4) (d : Space 3) (hd : ∀ i,0<d i)
    (sd : singular f d) (cop : ∀ v : Space 3,(∀ i,0≤v i) → 0≤cubic f castQ v)
    (ord : ∀ u,u∉Submodule.span ℝ {d} → 0<polar f castQ u d)
    (a : Point 4) (ha : a≠0) (ad : ∑ i,(a i:ℝ)*d i=0) :
    ∃ B W : ℕ,Correct (evaluate f) nonneg (solve f a B W) := by
  obtain ⟨c,hc,hm⟩ := curvature_margin f d (by
    intro u hu
    apply ord
    rintro h
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨one,_,j,hj⟩ := hu
    have z := congrFun hs j
    change s*d j=u j at z
    have sz := (mul_eq_zero.mp (z.trans hj)).resolve_right (hd j).ne'
    simp [sz] at hs
    simp [←hs] at one)
  obtain ⟨K,hK,bd⟩ := coefficient_bound f d
  exact ⟨_,_,solve_widths f d hd sd cop K c hK hc hm bd a ha ad _ _ (Nat.le_ceil _) (Nat.le_ceil _)⟩

open CubicSurfaceClassification CubicSurfaceField CubicRationalEnvelope CubicGaloisDescent in
theorem surface_reduction (f : Objective 4) (d : Space 3) (hd : ∀ i,0<d i)
    (one : d 0=1) (irrational : ¬∀ i,∃ q : ℚ,(q:ℝ)=d i)
    (zero : cubic f castQ d=0) (cop : ∀ v : Space 3,(∀ i,0≤v i) → 0≤cubic f castQ v)
    (irr : Irreducible (leading f : Poly 4 ℂ)) :
    CubicSurfaceOrthant.rationalPlane f ∨ ∃ a : Point 4,a≠0 ∧
      (∑ i,(a i:ℝ)*d i)=0 ∧ ∃ B W : ℕ,Correct (evaluate f) nonneg (solve f a B W) := by
  have pos : ∀ᶠ x in nhds d,0≤cubic f castQ x := by
    have near : ∀ᶠ x in nhds d,∀ i,0<x i := Filter.eventually_all.mpr
      (fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hd i)))
    filter_upwards [near] with x h using cop x (fun i => (h i).le)
  rcases surface f 0 d one irrational zero pos irr with plane|⟨nf,_,_,ordinary,_,_,_,a,an,env⟩
  · exact Or.inl plane
  · let φ := Complex.ofRealHom.comp (algebraMap (coordField d) ℝ)
    have mem : φ ∘ coord d ∈ conjugateSpan d := Submodule.subset_span ⟨φ,rfl⟩
    rw [env] at mem
    change (∑ i,(a i:ℂ)*(d i:ℂ))=0 at mem
    have ad : ∑ i,(a i:ℝ)*d i=0 := by exact_mod_cast mem
    obtain ⟨S,ds,sg,_⟩ := CubicSurfaceLocus.real_locus f zero pos
    exact Or.inr ⟨a,an,ad,ordinary_reduction f d hd ((sg _).1 ds) cop ordinary a an ad⟩

end
end CubicBoundaryComparison

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicBoundaryComparison.expansion_at,
    `CubicBoundaryComparison.split_support,
    `CubicBoundaryComparison.split_to_face,
    `CubicBoundaryComparison.curvature_margin,
    `CubicBoundaryComparison.coefficient_bound,
    `CubicBoundaryComparison.support_representative,
    `CubicBoundaryComparison.representative,
    `CubicBoundaryComparison.solve_widths,
    `CubicBoundaryComparison.facet_widths,
    `CubicBoundaryComparison.support_margin,
    `CubicBoundaryComparison.ordinary_facet,
    `CubicBoundaryComparison.ordinary_reduction,
    `CubicBoundaryComparison.surface_reduction]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
