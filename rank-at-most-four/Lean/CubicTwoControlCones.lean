import CubicIntervalCertificate

namespace CubicTwoControlCones
open CubicPolyhedra CubicCriticalTail CubicRealProjection CubicPolyhedralSingularCone
open RationalProjection OneRecessionDirection TernaryLeading TernarySlices CubicSingularJoins
open CubicRationalQuadraticCone
variable {n : ℕ}

def kernelOf (rows : List (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ a∈rows,∑ i,(a i:ℝ)*x i=0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy a ha; simp [mul_add,Finset.sum_add_distrib,hx a ha,hy a ha]
  smul_mem' := by
    intro t x hx a ha
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (a _:ℝ) t,←Finset.mul_sum,hx a ha,mul_zero]

def castPoint' (v : Point n) : Fin n → ℝ := fun i => v i

private def row (a : Fin n → ℚ) (b : ℚ) : Row n := ⟨a,0,b⟩
private def axis (i : Fin n) (s : ℚ) : Fin n → ℚ := fun k => if k=i then s else 0
private theorem axis_val (i : Fin n) (s : ℚ) (x : Fin n → ℝ) :
    value (row (axis i s) 0) x=(s:ℝ)*x i := by simp [value,row,axis,apply_ite,ite_mul]

/-- Find a nonnegative integral direction in the kernel with exactly the given support. -/
theorem support_ray (R : List (Fin n → ℚ)) (x : Fin n → ℝ) (hx : x∈kernelOf R)
    (nn : ∀ i,0≤x i) : ∃ v : Point n,castPoint' v∈kernelOf R ∧
      (∀ i,0≤v i) ∧ ∀ i,0<v i ↔ 0<x i := by
  classical
  let c := ∑ i, if 0<x i then (x i)⁻¹ else 0
  have large (i) (hi : 0<x i) : 1≤c*x i := by
    have h := Finset.single_le_sum (f:=fun j => if 0<x j then (x j)⁻¹ else 0)
      (fun j _ => by dsimp only; split <;> positivity) (Finset.mem_univ i)
    change (if 0<x i then (x i)⁻¹ else 0)≤c at h
    rw [if_pos hi] at h
    simpa [hi.ne'] using mul_le_mul_of_nonneg_right h hi.le
  let coords := (List.finRange n).flatMap fun i =>
    if 0<x i then [row (axis i (-1)) (-1)] else [row (axis i 1) 0,row (axis i (-1)) 0]
  let rs := (R.flatMap fun a => [row a 0,row (-a) 0]) ++ coords
  have spec (y : Fin n → ℝ) : (∀ r∈rs,holds r y) ↔ y∈kernelOf R ∧
      ∀ i,if 0<x i then 1≤y i else y i=0 := by
    have eq (a : Fin n → ℚ) : holds (row a 0) y ∧ holds (row (-a) 0) y ↔ ∑ i,(a i:ℝ)*y i=0 := by
      simp [holds,value,row,Finset.sum_neg_distrib,←le_antisymm_iff]
    have atAxis (i : Fin n) (s b : ℚ) : holds (row (axis i s) b) y ↔ (s:ℝ)*y i≤b := by
      change value (row (axis i s) 0) y≤(b:ℝ) ↔ _; rw [axis_val]
    simp only [rs,List.mem_append,or_imp,forall_and,List.mem_flatMap,forall_exists_index,
      and_imp,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq,coords,List.mem_finRange,true_implies]
    constructor
    · rintro ⟨h,g⟩
      refine ⟨fun a ha => (eq a).mp ⟨?_,?_⟩,fun i => ?_⟩
      · exact h.1 _ a ha rfl
      · exact h.2 _ a ha rfl
      · split <;> rename_i hi
        · have v := g (row (axis i (-1)) (-1)) i (by simp [hi])
          simpa [atAxis] using v
        · have p := g (row (axis i 1) 0) i (by simp [hi])
          have m := g (row (axis i (-1)) 0) i (by simp [hi])
          rw [atAxis] at p m; norm_num at p m; exact le_antisymm p m
    · rintro ⟨h,g⟩; constructor
      · constructor
        · rintro _ a ha rfl; exact ((eq a).mpr (h a ha)).1
        · rintro _ a ha rfl; exact ((eq a).mpr (h a ha)).2
      · intro r i hm
        have gi := g i
        by_cases hi : 0<x i
        · simp [hi] at hm gi; subst r; simpa [atAxis] using gi
        · simp [hi] at hm gi; rcases hm with rfl|rfl <;> simp [atAxis,gi]
  have yz : c • x∈kernelOf R := (kernelOf R).smul_mem c hx
  obtain ⟨q,hq⟩ := rational_feasible rs (c • x) ((spec _).mpr ⟨yz,fun i => by
    split <;> rename_i h
    · exact large i h
    · change c*x i=0; rw [le_antisymm (le_of_not_gt h) (nn i),mul_zero]⟩)
  have qr := (spec (fun i => (q i:ℝ))).mp (fun r hr => by
    have h := hq r hr
    change dot r.coeff q+r.level*0≤r.rhs at h
    simp only [mul_zero,add_zero,dot] at h
    change (∑ i,(r.coeff i:ℝ)*(q i:ℝ))≤_; exact_mod_cast h)
  let D := denominator q
  have dp : (0:ℝ)<D := by exact_mod_cast (Finset.prod_pos (fun i _ => (q i).den_pos) : 0<denominator q)
  have scale (i) : ((integral q i:ℤ):ℝ)=(D:ℝ)*(q i:ℝ) := by
    rw [mul_comm]; exact_mod_cast integral_eq q i
  refine ⟨integral q,?_,?_,?_⟩
  · exact (show castPoint' (integral q)=(D:ℝ) • fun i => (q i:ℝ) from funext scale) ▸
      (kernelOf R).smul_mem (D:ℝ) qr.1
  · intro i; have h := qr.2 i; split at h
    · exact_mod_cast (scale i ▸ mul_nonneg dp.le (zero_le_one.trans h) : (0:ℝ)≤ integral q i)
    · exact_mod_cast (by rw [scale,h,mul_zero] : (0:ℝ)≤ integral q i)
  · intro i; have h := qr.2 i; by_cases hi : 0<x i
    · rw [if_pos hi] at h; exact iff_of_true (by exact_mod_cast (scale i ▸ mul_pos dp (zero_lt_one.trans_le h) : (0:ℝ)< integral q i)) hi
    · rw [if_neg hi] at h
      apply iff_of_false _ hi
      intro H
      have hh : (0:ℝ)< integral q i := by exact_mod_cast H
      rw [scale,h,mul_zero] at hh
      exact hh.false


private noncomputable def supp (x : Fin n → ℝ) := Finset.univ.filter (fun i => 0<x i)

/-- Subtract the largest allowed multiple of the integral support ray. At least
one positive coordinate vanishes, so the construction terminates in dimension steps. -/
theorem decompose (R : List (Fin (n+1) → ℚ)) (x : Fin (n+1) → ℝ)
    (hx : x∈kernelOf R) (nn : ∀ i,0≤x i) :
    ∃ k,∃ U : Fin k → Point (n+1),∃ t : Weights k,
      (∀ j,0<t j) ∧ (∀ j i,0≤U j i) ∧ (∀ j,castPoint' (U j)∈kernelOf R) ∧ x=combine U t := by
  classical
  by_cases h : (supp x).Nonempty
  · obtain ⟨v,hv,vn,hp⟩ := support_ray R x hx nn
    obtain ⟨j,hj,least⟩ := (supp x).exists_min_image (fun i => x i/(v i:ℝ)) h
    have mem (i) : i∈supp x ↔ 0<x i := by simp [supp]
    have pv (i) (hi : i∈supp x) : 0<(v i:ℝ) := by exact_mod_cast (hp i).mpr ((mem i).mp hi)
    let c := x j/(v j:ℝ)
    have cp : 0<c := div_pos ((mem j).mp hj) (pv j hj)
    let y := x-c • castPoint' v
    have yn (i) : 0≤y i := by
      change 0≤x i-c*(v i:ℝ)
      by_cases hi : i∈supp x
      · exact sub_nonneg.mpr ((le_div_iff₀ (pv i hi)).mp (least i hi))
      · have vz : v i=0 := le_antisymm (le_of_not_gt (fun H => hi ((mem i).mpr ((hp i).mp H)))) (vn i)
        simp [vz,nn]
    have yj : y j=0 := by change x j-(x j/(v j:ℝ))*(v j:ℝ)=0; field_simp [(pv j hj).ne']
    have small : supp y ⊂ supp x := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro i hi
        have p : 0<x i-c*(v i:ℝ) := by simpa [supp,y,castPoint'] using hi
        exact (mem i).mpr (lt_of_le_of_lt (mul_nonneg cp.le (by exact_mod_cast vn i)) (sub_pos.mp p))
      · intro eq
        have absent : j∉supp y := by simp [supp,yj]
        exact absent (eq.symm ▸ hj)
    obtain ⟨k,U,t,tp,un,ker,rep⟩ := decompose R y ((kernelOf R).sub_mem hx ((kernelOf R).smul_mem c hv)) yn
    refine ⟨k+1,Fin.cons v U,Fin.cons c t,Fin.forall_fin_succ.mpr ?_,Fin.forall_fin_succ.mpr ?_,
      Fin.forall_fin_succ.mpr ?_,?_⟩
    · simpa using And.intro cp tp
    · simpa using And.intro vn un
    · simpa using And.intro hv ker
    · ext i; have H := congrFun rep i
      change x i-c*(v i:ℝ)=combine U t i at H
      simp only [combine,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at H ⊢; linarith
  · refine ⟨0,Fin.elim0,Fin.elim0,(fun j => j.elim0),(fun j => j.elim0),(fun j => j.elim0),?_⟩
    ext i; simp only [combine,Finset.univ_eq_empty,Finset.sum_empty]
    exact le_antisymm (le_of_not_gt (fun H => h ⟨i,by simp [supp,H]⟩)) (nn i)
termination_by (supp x).card
decreasing_by exact Finset.card_lt_card small


theorem derivative_polar (f : Objective (n+1)) (x y : Vec (n+1) ℝ) :
    derivH f x y=polar f castQ x y := by
  unfold polar
  induction f with
  | nil => simp [derivH,tri]
  | cons p ps ih =>
    have cons (a b c : Vec (n+1) ℝ) : tri (p::ps) castQ a b c=(p.1:ℝ)*atom a b c p.2+tri ps castQ a b c := rfl
    change (p.1:ℝ)*jetTerm x y p.2+derivH ps x y=_
    simp only [cons]; cases e : p.2 <;> simp only [atom,jetTerm] <;> linear_combination ih

/-- Rational equations need only be produced for the singular stratum through the
particular adverse point. The rows may change with the point and its support. -/
theorem cones_of_kernels (f : Objective (n+1))
    (cover : ∀ x,adverse f x → ∃ R : List (Fin (n+1) → ℚ), x∈kernelOf R ∧
      ∀ y∈kernelOf R,singular f y) : rationalCones f := by
  intro x hx
  obtain ⟨R,mem,all⟩ := cover x hx
  obtain ⟨k,U,t,tp,un,kr,rep⟩ := decompose R x mem (fun i => (hx.1.1 i).1)
  refine ⟨k,U,t,tp,un,?_,rep,?_⟩
  · by_contra! h
    obtain ⟨i,one⟩ := hx.1.2
    have z (j) : U j i=0 := le_antisymm (h j i) (un j i)
    have H := congrFun rep i
    simp [combine,z,one] at H
  · intro w _
    have eq : combine U w=∑ j,w j • castPoint' (U j) := by ext i; simp [combine,castPoint']
    have sg := all _ (eq ▸ (kernelOf R).sum_mem (fun j _ => (kernelOf R).smul_mem _ (kr j)))
    refine ⟨?_,(derivative_polar ..).trans (sg _)⟩
    have h : form f (combine U w)=cubic f castQ (combine U w) := by
      generalize combine U w = u
      clear hx tp un kr rep sg cover all
      induction f with
      | nil => rfl
      | cons p ps ih =>
        change (p.1:ℝ)*monH p.2 u+form ps u=(p.1:ℝ)*atom u u u p.2+cubic ps castQ u
        rw [ih]; cases p.2 <;> rfl
    exact h.trans (value_at_singular f _ sg)

open CubicSurfaceNodes CubicSurfaceField CubicSurfaceClassification in
theorem plane_kernel (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ))
    (plane : ¬NoSingularPlane f ℂ) (x : Vec 4 ℝ) (j : Fin 4) (one : x j=1)
    (sx : singular f x) : ∃ R : List (Fin 4 → ℚ),∀ y : Vec 4 ℝ,y∈kernelOf R ↔ singular f y := by
  obtain ⟨S,_,_,locus,k,A,B,graph⟩ := plane_coordinates f irr j (Complex.ofRealHom ∘ x)
    (by simp [one]) ((map_singular _ f x).mpr sx) plane
  let a (i : Fin 4) : Fin 4 → ℚ := axis i 1-axis j (A i)-axis k (B i)
  let R := (List.finRange 4).map a
  have ker (y : Vec 4 ℝ) : y∈kernelOf R ↔ singular f y := by
    rw [←map_singular Complex.ofRealHom f y,locus,graph]
    have eval (i) : (∑ l,((a i l):ℝ)*y l)=y i-(A i:ℝ)*y j-(B i:ℝ)*y k := by
      have dotAx (m : Fin 4) (s : ℚ) : (∑ l,((axis m s l):ℝ)*y l)=(s:ℝ)*y m := axis_val m s y
      simp only [a,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib,dotAx,Rat.cast_one,one_mul]
    constructor
    · intro h i
      have H := h (a i) (by simp [R])
      change (∑ l,((a i l):ℝ)*y l)=0 at H; rw [eval] at H
      change (y i:ℂ)= (y j:ℂ)*((A i:ℚ):ℂ)+(y k:ℂ)*((B i:ℚ):ℂ)
      exact_mod_cast (show y i=y j*(A i:ℝ)+y k*(B i:ℝ) by linarith only [H,mul_comm (A i:ℝ) (y j),mul_comm (B i:ℝ) (y k)])
    · rintro h r hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      rw [eval]
      have H := congrArg Complex.re (h i)
      simp [Function.comp_apply,Complex.mul_re] at H
      linarith only [H,mul_comm (A i:ℝ) (y j),mul_comm (B i:ℝ) (y k)]
  exact ⟨R,ker⟩

open CubicSurfaceNodes CubicSurfaceField CubicSurfaceClassification in
theorem singular_plane (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ))
    (plane : ¬NoSingularPlane f ℂ) : rationalCones f := by
  apply cones_of_kernels
  intro x hx
  have sx : singular f x := fun y => (derivative_polar f x y).symm.trans (hx.2.2.1 y)
  obtain ⟨j,one⟩ := hx.1.2
  obtain ⟨R,ker⟩ := plane_kernel f irr plane x j one sx
  exact ⟨R,(ker x).mpr sx,fun y hy => (ker y).mp hy⟩

/-- A rational hyperplane with anisotropic cubic restriction obstructs two controls
in dimension four. This includes a nonzero scalar times a cubic field norm. -/
theorem anisotropic_facet {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (C : V → ℚ) (z : V →ₗ[ℚ] ℚ) (facet : ∀ x,z x=0 → C x=0 → x=0)
    (U : Submodule ℚ V) (vanish : ∀ x∈U,C x=0) : Module.finrank ℚ U≤1 := by
  let l := z.comp U.subtype
  have inj : Function.Injective l := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have zero := facet x (show z x=0 from hx) (vanish x x.property)
    exact (Submodule.mem_bot ℚ).mpr (Subtype.ext zero)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end CubicTwoControlCones

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicTwoControlCones.support_ray,
    `CubicTwoControlCones.decompose,
    `CubicTwoControlCones.derivative_polar,
    `CubicTwoControlCones.cones_of_kernels,
    `CubicTwoControlCones.plane_kernel,
    `CubicTwoControlCones.singular_plane,
    `CubicTwoControlCones.anisotropic_facet]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
