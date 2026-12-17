import CubicBeyondThree
namespace CubicRealProjection
open RationalProjection
def value {n : ℕ} (r : Row n) (x : Fin n → ℝ) := ∑ i,(r.coeff i:ℝ)*x i
def holds {n : ℕ} (r : Row n) (x : Fin n → ℝ) := value r x≤r.rhs
theorem cons_val {n : ℕ} (r : Row (n+1)) (x : Fin (n+1) → ℝ) :
    value r x=(r.coeff 0:ℝ)*x 0+value r.drop (fun j => x j.succ) := by
  simp [value,Fin.sum_univ_succ,Row.drop]
theorem pair_val {n : ℕ} (p m : Row (n+1)) (x : Fin n → ℝ) :
    value (pair p m) x=value p.drop x/(p.coeff 0:ℝ)-value m.drop x/(m.coeff 0:ℝ) := by
  simp only [value,Row.drop,pair,Rat.cast_sub,Rat.cast_div,sub_mul,Finset.sum_sub_distrib,Finset.sum_div]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem forward {n : ℕ} (rs : List (Row (n+1))) (x : Fin (n+1) → ℝ) (h : ∀ r∈rs,holds r x) :
    ∀ s∈step rs,holds s (fun i => x i.succ) := by
  intro s hs
  simp only [step,List.mem_append,List.mem_map,List.mem_flatMap,zeros,pos,neg,List.mem_filter,decide_eq_true_eq] at hs
  rcases hs with ⟨r,⟨hr,h0⟩,rfl⟩|⟨p,⟨hp,hp0⟩,m,⟨hm,hm0⟩,rfl⟩
  · have hh := h r hr
    change value r x≤_ at hh; rw [cons_val,h0,Rat.cast_zero,zero_mul,zero_add] at hh
    exact hh
  · have pp : 0<(p.coeff 0:ℝ) := by exact_mod_cast hp0
    have mm : (m.coeff 0:ℝ)<0 := by exact_mod_cast hm0
    have p1 := h p hp; have m1 := h m hm
    change value p x≤_ at p1; change value m x≤_ at m1
    rw [cons_val] at p1 m1
    change value (pair p m) _≤_; rw [pair_val]
    change _≤((p.rhs/p.coeff 0-m.rhs/m.coeff 0:ℚ):ℝ)
    push_cast
    have a := (le_div_iff₀ pp).mpr (by linarith only [p1] : x 0*(p.coeff 0:ℝ)≤p.rhs-value p.drop (fun j => x j.succ))
    have b := (div_le_iff_of_neg mm).mpr (by linarith only [m1] : x 0*(m.coeff 0:ℝ) ≤ m.rhs-value m.drop (fun j => x j.succ))
    linarith only [show ((m.rhs:ℝ)-value m.drop (fun j => x j.succ))/(m.coeff 0:ℝ)≤((p.rhs:ℝ)-value p.drop (fun j => x j.succ))/(p.coeff 0:ℝ) from b.trans a,sub_div (p.rhs:ℝ) (value p.drop (fun j => x j.succ)) (p.coeff 0:ℝ),sub_div (m.rhs:ℝ) (value m.drop (fun j => x j.succ)) (m.coeff 0:ℝ)]

/-- The same rational Fourier--Motzkin elimination reconstructs a rational
feasible point from feasibility over the reals. -/
theorem rational_feasible {n : ℕ} (rs : List (Row n)) (x : Fin n → ℝ) (h : ∀ r∈rs,holds r x) :
    ∃ z : Fin n → ℚ,feasible rs z 0 := by
  induction n with
  | zero =>
    refine ⟨0,fun r hr => ?_⟩
    have hh := h r hr
    simp only [holds,value,Finset.univ_eq_empty,Finset.sum_empty] at hh
    simp [Row.holds,dot]; exact_mod_cast hh
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (step rs) _ (forward rs x h)
    exact ⟨_,step_backward hz⟩
end CubicRealProjection
namespace CubicRationalQuadraticCone
open RationalProjection CubicRealProjection Filter
open scoped Topology
variable {k : ℕ}
abbrev Weights (k : ℕ) := Fin k → ℝ
abbrev Coeff (k : ℕ) := Fin k → Fin k → ℚ
def bil (A : Coeff k) (x y : Weights k) := ∑ i,∑ j,(A i j:ℝ)*x i*y j
def sym (A : Coeff k) (i j : Fin k) := A i j+A j i
def grad (A : Coeff k) (x : Weights k) (i : Fin k) := ∑ j,(sym A i j:ℝ)*x j
theorem diagonal (A : Coeff k) (x : Weights k) :
    ∑ i,x i*grad A x i=2*bil A x x := by
  rw [two_mul]
  simp only [grad,sym,Rat.cast_add,add_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib,bil]
  have h : (∑ i,∑ j,x i*((A j i:ℝ)*x j))=∑ i,∑ j,(A i j:ℝ)*x i*x j := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  rw [h]; have h' : (∑ i,∑ j,x i*((A i j:ℝ)*x j))=∑ i,∑ j,(A i j:ℝ)*x i*x j := by
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  rw [h']

theorem shift (A : Coeff k) (x : Weights k) (l : Fin k) (s : ℝ) :
    bil A (fun i => x i+if i=l then s else 0) (fun i => x i+if i=l then s else 0)=
      bil A x x+s*grad A x l+s^2*(A l l:ℝ) := by
  have eq (i j : Fin k) :
    (A i j:ℝ)*(x i+if i=l then s else 0)*(x j+if j=l then s else 0)=
    (A i j:ℝ)*x i*x j+(if i=l then s*(A l j:ℝ)*x j else 0)+
    (if j=l then s*(A i l:ℝ)*x i else 0)+(if i=l then if j=l then s^2*(A l l:ℝ) else 0 else 0) := by
    by_cases hi : i=l <;> by_cases hj : j=l <;> simp [hi,hj] <;> ring
  unfold bil
  simp_rw [eq]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const_zero]
  simp only [grad,sym,Rat.cast_add,add_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib,←mul_assoc]
  abel

theorem at_zero (A : Coeff k) (x : Weights k) (pos : ∀ i,0<x i) (eq : bil A x x=0)
    (cop : ∀ t : Weights k,(∀ i,0<t i) → 0≤bil A t t) (i : Fin k) : grad A x i=0 := by
  let d := grad A x i
  let f (s : ℝ) := s*d+s^2*(A i i:ℝ)
  have loc : IsLocalMin f 0 := by
    have near : ∀ᶠ s : ℝ in 𝓝 0, -(x i)<s := lt_mem_nhds (by linarith [pos i])
    filter_upwards [near] with s hs
    have nn (j : Fin k) : 0<x j+(if j=i then s else 0) := by
      by_cases he : j=i
      · subst j; simp; linarith
      · simpa [he] using pos j
    have hh := cop _ nn
    rw [shift,eq,zero_add] at hh
    simpa [f,d] using hh
  have dh : HasDerivAt f d 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const d).add (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (A i i:ℝ))) using 1 <;> simp [f]
  exact loc.hasDerivAt_eq_zero dh

def eqRow (A : Coeff k) (i : Fin k) (e : ℚ) : Row k := ⟨fun j => e*sym A i j,0,0⟩
def posRow (i : Fin k) : Row k := ⟨fun j => if j=i then -1 else 0,0,-1⟩
def rows (A : Coeff k) := (List.finRange k).flatMap fun i => [eqRow A i 1,eqRow A i (-1),posRow i]
theorem eq_eval (A : Coeff k) (x : Weights k) (i : Fin k) (e : ℚ) :
    value (eqRow A i e) x=(e:ℝ)*grad A x i := by
  simp [eqRow,value,grad,Finset.mul_sum,mul_assoc]
theorem pos_eval (x : Weights k) (i : Fin k) : value (posRow i) x= -x i := by
  simp [posRow,value,apply_ite Rat.cast,ite_mul,Finset.sum_ite_eq']
theorem feasible_rows (A : Coeff k) (x : Weights k) :
    (∀ r∈rows A,holds r x) ↔ ∀ i,grad A x i=0 ∧ 1≤x i := by
  have spec (r : Row k) : r∈rows A ↔ ∃ i,r=eqRow A i 1 ∨ r=eqRow A i (-1) ∨ r=posRow i := by
    simp [rows,List.mem_flatMap]
  have eqh (i) (e : ℚ) : holds (eqRow A i e) x ↔ (e:ℝ)*grad A x i≤0 := by
    unfold holds; rw [eq_eval]; simp [eqRow]
  have ph (i) : holds (posRow i) x ↔ 1≤x i := by
    unfold holds; rw [pos_eval]; change -x i≤((-1:ℚ):ℝ) ↔ _; simp
  constructor
  · intro h i
    have p := (eqh i 1).mp (h _ ((spec _).mpr ⟨i,Or.inl rfl⟩))
    have m := (eqh i (-1)).mp (h _ ((spec _).mpr ⟨i,Or.inr (Or.inl rfl)⟩))
    norm_num at p m
    exact ⟨le_antisymm p m,(ph i).mp (h _ ((spec _).mpr ⟨i,Or.inr (Or.inr rfl)⟩))⟩
  · intro h r hr
    obtain ⟨i,e|e|e⟩ := (spec r).mp hr <;> subst r
    · rw [eqh,(h i).1,mul_zero]
    · rw [eqh,(h i).1,mul_zero]
    · exact (ph i).mpr (h i).2

theorem rational_kernel (A : Coeff k) (x : Weights k) (pos : ∀ i,0<x i) (zero : ∀ i,grad A x i=0) :
    ∃ q : Fin k → ℚ,(∀ i,0<q i) ∧ bil A (fun i => q i) (fun i => q i)=0 := by
  let C := ∑ i,(x i)⁻¹
  have z (i) : grad A (fun j => C*x j) i=0 := by
    have eq : grad A (fun j => C*x j) i=C*grad A x i := by
      simp only [grad,Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [eq,zero,mul_zero]
  have p (i) : 1≤C*x i := by
    have h : (x i)⁻¹≤C := Finset.single_le_sum (f:=fun j => (x j)⁻¹) (fun j _ => (inv_pos.mpr (pos j)).le) (Finset.mem_univ i)
    simpa [(pos i).ne'] using mul_le_mul_of_nonneg_right h (pos i).le
  obtain ⟨q,hq⟩ := rational_feasible (rows A) (fun i => C*x i) ((feasible_rows ..).mpr (fun i => ⟨z i,p i⟩))
  have rh : ∀ r∈rows A,holds r (fun i => q i) := by
    intro r hr
    have h := hq r hr
    change dot r.coeff q+r.level*0≤r.rhs at h
    simp only [mul_zero,add_zero,dot] at h
    change (∑ i,(r.coeff i:ℝ)*(q i:ℝ))≤_; exact_mod_cast h
  have hp := (feasible_rows ..).mp rh
  refine ⟨q,fun i => by exact_mod_cast zero_lt_one.trans_le (hp i).2,?_⟩
  have hh := diagonal A (fun i => q i)
  simp only [fun i => (hp i).1,mul_zero,Finset.sum_const_zero] at hh
  linarith

theorem rational_nonpos (A : Coeff k) (x : Weights k) (px : ∀ i,0<x i) (q : bil A x x≤0) :
    ∃ z : Fin k → ℚ,(∀ i,0<z i) ∧ bil A (fun i => z i) (fun i => z i)≤0 := by
  by_cases h : ∀ t : Weights k,(∀ i,0<t i) → 0≤bil A t t
  · obtain ⟨z,hp,hz⟩ := rational_kernel A x px (at_zero A x px (le_antisymm q (h x px)) h)
    exact ⟨z,hp,hz.le⟩
  · push_neg at h
    obtain ⟨t,pt,neg⟩ := h
    let O : Set (Weights k) := {z | (∀ i,0<z i) ∧ bil A z z<0}
    have op : IsOpen O := by
      apply IsOpen.inter
      · change IsOpen {x : Weights k | ∀ i,0<x i}
        rw [show {x : Weights k | ∀ i,0<x i}=⋂ i,{x | 0<x i} by ext; simp]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
      · change IsOpen {z : Weights k | bil A z z<0}; apply isOpen_lt _ continuous_const; unfold bil; fun_prop
    have dr : DenseRange (fun z : Fin k → ℚ => fun i => (z i:ℝ)) := DenseRange.piMap (fun _ => Rat.denseRange_cast)
    obtain ⟨z,hp,hn⟩ := dr.exists_mem_open op (show O.Nonempty from ⟨t,pt,neg⟩)
    exact ⟨z,fun i => by have hv : (0:ℝ)<(z i:ℝ) := hp i; exact_mod_cast hv,hn.le⟩
end CubicRationalQuadraticCone
namespace CubicPolyhedralSingularCone
open CubicPolyhedra CubicRationalQuadraticCone CubicCriticalTail CubicSecondOrder TernaryLeading TernarySlices OneRecessionDirection
variable {k n : ℕ}
def combine (U : Fin k → Point (n+1)) (t : Weights k) (l : Fin (n+1)) : ℝ := ∑ i,t i*(U i l:ℝ)
def monoMat (U : Fin k → Point (n+1)) : Monomial (n+1) → Coeff k
  | .quadratic l m => fun i j => (U i l:ℚ)*U j m
  | _ => 0
def quadMat (U : Fin k → Point (n+1)) (f : Objective (n+1)) : Coeff k := fun i j =>
  (f.map (fun t => t.1*monoMat U t.2 i j)).sum
theorem pull (f : Objective (n+1)) (U : Fin k → Point (n+1)) (t : Weights k) :
    quad f (combine U t)=bil (quadMat U f) t t := by
  have mon (m) : monQ m (combine U t)=bil (monoMat U m) t t := by
    cases m <;> simp [monQ,monoMat,bil,combine,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  induction f with
  | nil => simp [quad,quadMat,bil]
  | cons h f ih =>
    obtain ⟨c,m⟩ := h
    change (c:ℝ)*monQ m (combine U t)+quad f (combine U t)=_
    rw [mon,ih]
    simp only [quadMat,bil,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem lift (f : Objective (n+1)) (U : Fin k → Point (n+1)) (t : Weights k)
    (hp : ∀ j,0<t j) (hu : ∀ j i,0≤U j i) (nz : ∃ j i,0<U j i)
    (q : quad f (combine U t)≤0)
    (zero : ∀ w : Weights k,(∀ j,0<w j) → form f (combine U w)=0 ∧ derivH f (combine U w) 1=0) :
    ∃ v,critical f v := by
  rw [pull] at q
  obtain ⟨z,zpos,cap⟩ := rational_nonpos (quadMat U f) t hp q
  let D := denominator z
  have dp : 0<D := Finset.prod_pos (fun i _ => (z i).den_pos)
  let p := integral z
  have pe (j) : (p j:ℝ)=(D:ℝ)*(z j:ℝ) := by
    have he := integral_eq z j
    have h' : ((p j):ℚ)=D*z j := by simpa [D,p,mul_comm] using he
    exact_mod_cast h'
  have hpos (j) : 0<p j := by exact_mod_cast (pe j ▸ mul_pos (show (0:ℝ)<D by exact_mod_cast dp) (show (0:ℝ)<z j by exact_mod_cast zpos j) : (0:ℝ)<p j)
  let v : Point (n+1) := fun l => ∑ i,p i*U i l
  have vp (l) : 0≤v l := Finset.sum_nonneg fun i _ => mul_nonneg (hpos i).le (hu i l)
  obtain ⟨j,i,hn⟩ := nz
  have ne : v≠0 := by
    intro e
    have hh : p j*U j i≤v i := Finset.single_le_sum (f:=fun l => p l*U l i) (fun l _ => mul_nonneg (hpos l).le (hu l i)) (Finset.mem_univ j)
    rw [e] at hh; exact (not_lt_of_ge hh) (mul_pos (hpos j) hn)
  have cast : castPoint v=combine U (fun j => p j) := by ext l; simp [castPoint,combine,v]
  obtain ⟨hz,hg⟩ := zero (fun j => p j) (fun j => by change (0:ℝ)<(p j:ℝ); exact_mod_cast hpos j)
  have scal : combine U (fun j => (p j:ℝ))=(D:ℝ) • combine U (fun j => z j) := by
    ext l; simp only [combine,pe,Finset.mul_sum,mul_assoc,Pi.smul_apply,smul_eq_mul]
  have hd := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (D:ℝ)) cap
  rw [←pull] at hd
  have hq : quad f (castPoint v)≤0 := by rw [cast,scal,quad_scale]; exact hd
  rw [←cast] at hz hg
  refine ⟨v,ne,vp,?_,?_,?_⟩
  · change form f (fun l => (v l:ℝ))=0 at hz; rw [←lead_eq] at hz; exact_mod_cast hz
  · rw [←delta_quad] at hg; exact_mod_cast hg
  · change quad f (fun l => (v l:ℝ))≤0 at hq; rw [←lowQ_eq] at hq; exact_mod_cast hq

def rationalCones (f : Objective (n+1)) := ∀ x,adverse f x → ∃ k,∃ U : Fin k → Point (n+1),∃ t : Weights k,
    (∀ j,0<t j) ∧ (∀ j i,0≤U j i) ∧ (∃ j i,0<U j i) ∧ x=combine U t ∧
      ∀ w : Weights k,(∀ j,0<w j) → form f (combine U w)=0 ∧ derivH f (combine U w) 1=0

theorem witness (f : Objective (n+1)) (h : rationalCones f) : rationalWitness f := by
  rintro ⟨x,hx⟩
  obtain ⟨k,U,t,hp,hu,nz,rfl,hz⟩ := h x hx
  exact lift f U t hp hu nz hx.2.2.2 hz
end CubicPolyhedralSingularCone
namespace CubicFaceDescent
open CubicPolyhedra CubicOrthantReduction CubicDifferences IntegerLineOptimizer OneRecessionDirection RationalProjection
open TernaryLeading CubicSecondOrder TernarySlices TernaryLineDescent CubicCriticalTail
open CubicFiberReduction CubicRegularEnds
variable {n : ℕ}
def OnFaces (run : Lower n) (f : Objective n) := ∀ v A,A∈faces v →
    Correct (evaluate f) (fun x => inPoly A (rational x)) (run f A)
theorem union (run : Lower n) (f : Objective n) (As : List (HPoly n)) (hs : ∀ A∈As,Correct (evaluate f) (fun x => inPoly A (rational x)) (run f A)) :
    Correct (evaluate f) (Covered As) (onUnion run f As) := by
  induction As with
  | nil => simp [Covered,onUnion,Correct]
  | cons A As ih =>
    convert merge_correct (hs A List.mem_cons_self)
      (ih (fun B hb => hs B (List.mem_cons_of_mem _ hb))) using 2
    simp [Covered,List.mem_cons,or_and_right,exists_or]

theorem linear (run : Lower n) (f : Objective n) {v : Point n} (hf : OnFaces run f) (hg₀ : OnFaces run (delta f v)) (hv : v≠0) (hn : nonneg v)
    (hinv : ∀ x, evaluate (delta f v) (x+v)=evaluate (delta f v) x) :
    Correct (evaluate f) nonneg (linearRay run f v) := by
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
  have hg := negative_spec g _ _ (union run g (faces v) (hg₀ v))
  change Correct _ _ (if negative g (onUnion run g (faces v)) then _ else _)
  split <;> rename_i h
  · obtain ⟨y,hy,hs⟩ := hg.mp h
    intro B
    obtain ⟨k,hk⟩ := exists_nat_gt ((evaluate f y-B)/(-evaluate g y))
    have ht := (div_lt_iff₀ (neg_pos.mpr hs)).mp hk
    exact ⟨_,ray_nonneg ((faces_spec ..).1 hy).1 hn k,by rw [rayf]; linarith⟩
  · apply BinaryQuadraticMinimum.dominated (union run f _ (hf v))
      (fun y hy => ((faces_spec ..).1 hy).1)
    intro x hx
    obtain ⟨y,hy,m,rfl⟩ := split hv hn hx
    have hpos : 0≤evaluate g y := le_of_not_gt (fun hbad => h (hg.mpr ⟨y,hy,hbad⟩))
    exact ⟨y,hy,by rw [rayf]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hpos)⟩

theorem fiber (low : Lower (n+1)) (f : Objective (n+1)) (hf : OnFaces low f) (hg : ∀ v,OnFaces low (delta f v)) (hc : copositive f) {v : Point (n+1)} (hv : critical f v) :
    Correct (evaluate f) nonneg (fiberAnswer low f v) := by
  obtain ⟨hne,hn,hz,hvcrit,hq⟩ := hv
  have he : form f (castPoint v)=0 := by unfold castPoint; rw [← lead_eq]; exact_mod_cast hz
  have h₁ : derivH f (castPoint v) 1=0 := by rw [← delta_quad]; exact_mod_cast hvcrit
  have h₂ := inward_zero f hc (x:=castPoint v) (fun i => by change (0:ℝ)≤v i; exact_mod_cast hn i) he h₁
  have hdiff (x : Point (n+1)) : evaluate (delta (delta f v) v) x=2*lowQ f v := by
    have h := second_identity f v x
    rw [he,h₂,show quad f (castPoint v)=(lowQ f v:ℝ) from (lowQ_eq ..).symm] at h
    simp only [mul_zero,zero_add] at h
    exact_mod_cast h
  unfold fiberAnswer
  split <;> rename_i h
  · apply CubicNegativeSecondOrder.unbounded f (x:=castPoint v)
    · intro i; change (0:ℝ)≤(v i:ℝ); exact_mod_cast hn i
    · exact he
    · unfold castPoint; rw [← lowQ_eq]; exact_mod_cast h
  · apply linear low f hf (hg v) hne hn
    intro x; have ht := hdiff x; rw [delta_eval] at ht; linarith

theorem tail (low : Lower (n+1)) (f : Objective (n+1)) (hf : OnFaces low f) (hc : copositive f) (B : ℕ) (p : ℕ × ℕ)
    (h : admissible (shift f B) p) : Correct (evaluate f) nonneg (tailAnswer low f B p) := by
  convert merge_correct (union low f _ (hf _)) (deep_correct f hc B p h) using 2
  rename_i x; rw [faces_spec]
  constructor
  · intro hx
    by_cases ht : ∀ i,(B:ℤ)≤x i
    · exact Or.inr ht
    · push_neg at ht; obtain ⟨i,hi⟩ := ht; left; refine ⟨hx,i,?_⟩
      simpa [strip] using (show x i<((B+1:ℕ):ℤ) by omega)
  · rintro (h|h)
    · exact h.1
    · exact fun i => (Int.natCast_nonneg _).trans (h i)

theorem correct (low : Lower (n+1)) (f : Objective (n+1)) (hf : OnFaces low f) (hg : ∀ v,OnFaces low (delta f v)) (hc : copositive f) (hr : rationalWitness f) :
    Correct (evaluate f) nonneg (CubicCriticalTail.solve low f hc hr) := by
  let z := Encodable.choose (exists_certificate f hc hr)
  have hz : passes f z := Encodable.choose_spec (exists_certificate f hc hr)
  change Correct _ _ (run low f z)
  cases he : z with
  | inl p => rw [he] at hz; exact tail low f hf hc p.1 p.2 hz
  | inr v => rw [he] at hz; exact fiber low f hf hg hc hz


end CubicFaceDescent
namespace CubicPositiveLeading
open CubicPolyhedra TernarySlices CubicSecondOrder CubicCriticalTail TernaryLeading CubicPolyhedralSingularCone
open CubicRationalQuadraticCone IntegerMonoidCover CubicOrthantReduction
variable {n : ℕ}
def ok (t : ℚ × Monomial n) : Bool :=
  match t.2 with | .cubic .. => decide (0≤t.1) | _ => true
def Positive (f : Objective n) : Prop := f.all ok=true
instance (f : Objective n) : Decidable (Positive f) := inferInstanceAs (Decidable (f.all ok=true))
private theorem nn (p : ℚ × Monomial (n+1)) (hp : ok p=true) (x : Fin (n+1) → ℝ) (hx : ∀ i,0≤x i) :
    0≤(p.1:ℝ)*monH p.2 x ∧ 0≤(p.1:ℝ)*jetTerm x 1 p.2 := by
  obtain ⟨c,m⟩ := p
  cases m with
  | cubic i j k =>
    have h : 0≤c := of_decide_eq_true hp
    have h' : (0:ℝ)≤c := by exact_mod_cast h
    simp only [monH,jetTerm,Pi.one_apply,mul_one,one_mul]
    have hi := hx i; have hj := hx j; have hk := hx k
    constructor <;> positivity
  | _ => simp [monH,jetTerm]

theorem nonnegative (f : Objective (n+1)) (hp : Positive f) (x : Fin (n+1) → ℝ) (hx : ∀ i,0≤x i) :
    0≤form f x ∧ 0≤derivH f x 1 := by
  induction f with
  | nil => simp [form,derivH]
  | cons p f ih =>
    have hh : ok p=true ∧ Positive f := by simpa [Positive] using hp
    exact ⟨add_nonneg (nn p hh.1 x hx).1 (ih hh.2).1,add_nonneg (nn p hh.1 x hx).2 (ih hh.2).2⟩

private theorem mono_zero (p : ℚ × Monomial (n+1)) (x y : Fin (n+1) → ℝ) (hx : ∀ i,0≤x i)
    (supp : ∀ i,x i=0 → y i=0) (h : (p.1:ℝ)*jetTerm x 1 p.2=0) :
    (p.1:ℝ)*monH p.2 y=0 ∧ (p.1:ℝ)*jetTerm y 1 p.2=0 := by
  obtain ⟨c,m⟩ := p
  cases m with
  | cubic i j k =>
    rcases mul_eq_zero.mp h with hc|hz
    · simp [hc]
    simp only [jetTerm,Pi.one_apply,one_mul,mul_one] at hz
    have move (i j : Fin (n+1)) (h : x i*x j=0) : y i*y j=0 :=
      (mul_eq_zero.mp h).elim (fun e => by rw [supp i e,zero_mul]) (fun e => by rw [supp j e,mul_zero])
    have h₁ := move j k (by linarith only [hz,mul_nonneg (hx i) (hx k),mul_nonneg (hx i) (hx j),mul_nonneg (hx j) (hx k)])
    have h₂ := move i k (by linarith only [hz,mul_nonneg (hx i) (hx k),mul_nonneg (hx i) (hx j),mul_nonneg (hx j) (hx k)])
    have h₃ := move i j (by linarith only [hz,mul_nonneg (hx i) (hx k),mul_nonneg (hx i) (hx j),mul_nonneg (hx j) (hx k)])
    simp [monH,jetTerm,h₁,h₂,h₃]
  | _ => simp [monH,jetTerm]

theorem support_zero (f : Objective (n+1)) (hp : Positive f) (x y : Fin (n+1) → ℝ)
    (hx : ∀ i,0≤x i) (supp : ∀ i,x i=0 → y i=0) (hz : derivH f x 1=0) :
    form f y=0 ∧ derivH f y 1=0 := by
  induction f with
  | nil => simp [form,derivH]
  | cons p f ih =>
    have hh : ok p=true ∧ Positive f := by simpa [Positive] using hp
    change (p.1:ℝ)*jetTerm x 1 p.2+derivH f x 1=0 at hz
    have a := (nn p hh.1 x hx).2
    have b := (nonnegative f hh.2 x hx).2
    obtain ⟨h₁,h₂⟩ := mono_zero p x y hx supp (by linarith)
    obtain ⟨h₃,h₄⟩ := ih hh.2 (by linarith)
    exact ⟨by change (p.1:ℝ)*monH p.2 y+form f y=0; rw [h₁,h₃,add_zero],by change (p.1:ℝ)*jetTerm y 1 p.2+derivH f y 1=0; rw [h₂,h₄,add_zero]⟩

noncomputable def axes (x : Fin (n+1) → ℝ) (j i : Fin (n+1)) : ℤ := if i=j then (if x i=0 then 0 else 1) else 0
theorem coordinates (x : Fin (n+1) → ℝ) (w : Weights (n+1)) (i : Fin (n+1)) :
    combine (axes x) w i=if x i=0 then 0 else w i := by
  classical
  by_cases h : x i=0 <;> simp [combine,axes,h,apply_ite Int.cast,mul_ite,Finset.sum_ite_eq]
theorem cones (f : Objective (n+1)) (hp : Positive f) : rationalCones f := by
  intro x hx
  let t : Weights (n+1) := fun i => if x i=0 then 1 else x i
  have hn (i) := (hx.1.1 i).1
  obtain ⟨i,hi⟩ := hx.1.2
  refine ⟨n+1,axes x,t,?_,?_,⟨i,i,by simp [axes,hi]⟩,?_,?_⟩
  · intro j; dsimp [t]; split <;> rename_i h
    · exact zero_lt_one
    · exact lt_of_le_of_ne (hn j) (Ne.symm h)
  · intro j l; unfold axes; split_ifs <;> decide
  · ext j; rw [coordinates]; by_cases h : x j=0 <;> simp [h,t]
  · intro w _; apply support_zero f hp x _ hn _ (hx.2.2.1 1)
    intro j hj; simp [coordinates,hj]
theorem cop (f : Objective (n+1)) (h : Positive f) : copositive f := fun x hx => (nonnegative f h x hx).1
theorem critical_witness (f : Objective (n+1)) (h : Positive f) : rationalWitness f := witness f (cones f h)
end CubicPositiveLeading
namespace CubicPositiveCharts
open CubicPolyhedra CubicOrthantReduction CubicPositiveLeading IntegerMonoidCover
open OneRecessionDirection TernarySlices
variable {n : ℕ}
def nonnegRays (c : Cell n) := ∀ j i,0≤c.rays.get j i
private theorem factor_nn (c : Cell n) (h : nonnegRays c) (i : Fin n) {a : ℚ} {j : Fin c.rays.length}
    (hm : (a,some j)∈factors c i) : 0≤a := by
  simp only [factors,List.mem_cons,List.mem_map] at hm
  rcases hm with h'|⟨k,_,hk⟩
  · cases h'
  · cases hk; exact_mod_cast h j i
private theorem expansion {k : ℕ} (a : ℚ) (s t u : List (Factor k))
    (h : ∀ (i j l : Fin k) (p q r : ℚ),(p,some i)∈s → (q,some j)∈t → (r,some l)∈u → 0≤a*p*q*r) :
    Positive (expand3 a s t u) := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨⟨p,i⟩,hp,hi⟩ := List.mem_flatMap.mp he
  obtain ⟨⟨q,j⟩,hq,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨⟨r,l⟩,hr,rfl⟩ := List.mem_map.mp hj
  cases i <;> cases j <;> cases l <;> simp [term,ok]
  apply h <;> assumption

theorem stable (c : Cell n) (f : Objective n) (hr : nonnegRays c) (hf : Positive f) :
    Positive (pullback c f) := by
  apply List.all_eq_true.mpr; intro e he
  obtain ⟨⟨a,m⟩,hm,he⟩ := List.mem_flatMap.mp he
  have ha := List.all_eq_true.mp hf _ hm
  have hh : Positive (expandTerm c a m) := by
    cases m with
    | constant => simp [Positive,expandTerm,ok]
    | linear i => apply expansion; simp [unitFactor]
    | quadratic i j => apply expansion; simp [unitFactor]
    | cubic i j k =>
      apply expansion; intro l m n p q r hp hq hr'
      exact mul_nonneg (mul_nonneg (mul_nonneg (of_decide_eq_true ha) (factor_nn _ hr _ hp)) (factor_nn _ hr _ hq)) (factor_nn _ hr _ hr')
  exact List.all_eq_true.mp hh _ he

theorem orthant_recession {x : Fin n → ℝ} (h : x∈realRecession (orthant n)) (i : Fin n) : 0≤x i := by
  have hh := h ⟨-(axis i),0⟩ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  change (∑ j,((-(axis i) j:ℚ):ℝ)*x j)≤0 at hh
  simpa [axis,apply_ite Rat.cast,ite_mul,Finset.sum_ite_eq',Finset.sum_neg_distrib] using hh

theorem face_rays (v : Point n) (A) (ha : A∈faces v) (c) (hc : c∈cover A) : nonnegRays c := by
  intro j i
  have h := ((cover_correct A).1 c hc).2.1 _ (List.get_mem _ j)
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  have ho : realVec (c.rays.get j)∈realRecession (orthant n) := fun r hr => h r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have hz := orthant_recession ho i
  change (0:ℝ)≤((c.rays.get j i:ℤ):ℝ) at hz
  exact_mod_cast hz
end CubicPositiveCharts
namespace CubicPositiveMinimum
open CubicPolyhedra CubicOrthantReduction CubicPositiveLeading CubicPositiveCharts CubicFaceDescent
open RationalProjection IntegerLineOptimizer TernarySlices IntegerMonoidCover OneRecessionDirection CubicEssentialForms CubicDifferences
def fallback {k : ℕ} (f : Objective k) := transport TernaryQuadratic.toNatPoint (CubicEssentialMinimum.solve f (orthant k))
def extend (lower : OrthantSolver) : OrthantSolver
  | 0,f => RankThreeMinimum.localSolve 0 f
  | n+1,f =>
    if n+1≤3 then RankThreeMinimum.localSolve _ f else if hp : Positive f then
      transport TernaryQuadratic.toNatPoint
        (CubicCriticalTail.solve (CubicOrthantReduction.solve lower) f (cop f hp) (critical_witness f hp))
    else fallback f
def level : ℕ → OrthantSolver
  | 0 => RankThreeMinimum.localSolve
  | b+1 => extend (level b)
def InClass {k : ℕ} (f : Objective k) := k≤3 ∨ Positive f ∨ Factors 3 f
def LocalCorrect (L : OrthantSolver) (k : ℕ) (f : Objective k) :=
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (L k f)

theorem on_faces {n b : ℕ} (alg : OrthantSolver) (limit : n≤3+b)
    (ih : ∀ k (f : Objective k),k≤3+b → InClass f → LocalCorrect alg k f)
    (f : Objective (n+1)) (h : Positive f ∨ Factors 3 f) : OnFaces (CubicOrthantReduction.solve alg) f := by
  intro v A ha
  simp only [CubicOrthantReduction.solve,(cover_correct A).2]
  apply CubicEssentialMinimum.onCells_of_local; intro c hc
  have hd := CubicFiberReduction.faces_drop v _ ha
  have bound := ((cover_correct A).1 c hc).2.2.2
  apply ih _ _ (by omega); apply Or.inr
  exact h.imp (stable c f (face_rays v A ha c hc)) (factors_pullback c f)

attribute [local irreducible] CubicCriticalTail.solve RankThreeMinimum.localSolve CubicEssentialMinimum.solve
theorem local_correct (b k : ℕ) (f : Objective k) (bound : k≤3+b) (hf : InClass f) :
    LocalCorrect (level b) k f := by
  induction b generalizing k with
  | zero => exact RankThreeMinimum.local_correct _ _ (by omega)
  | succ b ih =>
    cases k with
    | zero => exact RankThreeMinimum.local_correct 0 f (by decide)
    | succ n =>
      change Correct _ _ (extend (level b) (n+1) f)
      simp only [extend]
      split
      · exact RankThreeMinimum.local_correct _ _ ‹_›
      · rename_i rank
        split
        · rename_i hp
          apply TernaryQuadratic.toNat_correct
          apply CubicFaceDescent.correct
          · exact on_faces _ (by omega) ih f (Or.inl hp)
          · intro v; exact on_faces _ (by omega) ih _ (Or.inr (quadratic_factors _ _ (delta_low f v)))
        · rename_i hn
          have hfac := (hf.resolve_left rank).resolve_left hn
          apply TernaryQuadratic.toNat_correct
          have h := CubicEssentialMinimum.solve_correct f (orthant _) (CubicEssentialMinimum.charts_of_factors f _ hfac)
          simpa only [orthant_spec] using h

def solve {n : ℕ} (f : Objective n) (A : HPoly n) := CubicOrthantReduction.solve (level n) f A
def Charts {n : ℕ} (f : Objective n) (A : HPoly n) := ∀ c∈cover A,InClass (pullback c f)
theorem solve_correct {n : ℕ} (f : Objective n) (A : HPoly n) (h : Charts f A) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A) := by
  simp only [solve,CubicOrthantReduction.solve,(cover_correct A).2]
  apply CubicEssentialMinimum.onCells_of_local; intro c hc
  have hr : rank A≤n := by unfold rank; simpa using Submodule.finrank_le (Submodule.span ℝ (realRecession A))
  have hb := ((cover_correct A).1 c hc).2.2.2
  exact local_correct n _ _ (by omega) (h c hc)

theorem orthant_charts {n : ℕ} (f : Objective n) (hp : Positive f) : Charts f (orthant n) := by
  intro c hc; apply Or.inr; apply Or.inl; apply stable _ _ _ hp; intro j i
  have h := ((cover_correct _).1 c hc).2.1 _ (List.get_mem _ j)
  have hz := orthant_recession h i
  change (0:ℝ)≤((c.rays.get j i:ℤ):ℝ) at hz
  exact_mod_cast hz

theorem orthant_minimum {n : ℕ} (f : Objective n) (h : Positive f) :
    Correct (evaluate f) nonneg (solve f (orthant n)) := by
  simpa only [orthant_spec] using solve_correct f (orthant n) (orthant_charts f h)

def threshold {n : ℕ} (f : Objective n) (A : HPoly n) (T : ℚ) : Bool :=
  match solve f A with
  | .empty => false
  | .unbounded => true
  | .minimum x => decide (evaluate f x≤T)

theorem threshold_correct {n : ℕ} (f : Objective n) (A : HPoly n) (h : Charts f A) (T : ℚ) :
    threshold f A T=true ↔ ∃ x,inPoly A (rational x) ∧ evaluate f x≤T := by
  have H := solve_correct f A h
  unfold threshold
  cases he : solve f A with
  | empty => rw [he] at H; simp only [Bool.false_eq_true,false_iff]; rintro ⟨x,hx,_⟩; exact H x hx
  | unbounded => rw [he] at H; obtain ⟨x,hx,ht⟩ := H T; exact ⟨fun _ => ⟨x,hx,ht.le⟩,fun _ => rfl⟩
  | minimum x => rw [he] at H; rw [decide_eq_true_eq]; exact ⟨fun ht => ⟨x,H.1,ht⟩,fun ⟨y,hy,ht⟩ => (H.2 _ hy).trans ht⟩
end CubicPositiveMinimum
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let claims : List Name := [`CubicRealProjection.cons_val,
    `CubicRealProjection.pair_val,
    `CubicRealProjection.forward,
    `CubicRealProjection.rational_feasible,
    `CubicRationalQuadraticCone.diagonal,
    `CubicRationalQuadraticCone.shift,
    `CubicRationalQuadraticCone.at_zero,
    `CubicRationalQuadraticCone.eq_eval,
    `CubicRationalQuadraticCone.pos_eval,
    `CubicRationalQuadraticCone.feasible_rows,
    `CubicRationalQuadraticCone.rational_kernel,
    `CubicRationalQuadraticCone.rational_nonpos,
    `CubicPolyhedralSingularCone.pull,
    `CubicPolyhedralSingularCone.lift,
    `CubicPolyhedralSingularCone.witness,
    `CubicFaceDescent.union,
    `CubicFaceDescent.linear,
    `CubicFaceDescent.fiber,
    `CubicFaceDescent.tail,
    `CubicFaceDescent.correct,
    `CubicPositiveLeading.nonnegative,
    `CubicPositiveLeading.support_zero,
    `CubicPositiveLeading.coordinates,
    `CubicPositiveLeading.cones,
    `CubicPositiveLeading.cop,
    `CubicPositiveLeading.critical_witness,
    `CubicPositiveCharts.stable,
    `CubicPositiveCharts.orthant_recession,
    `CubicPositiveCharts.face_rays,
    `CubicPositiveMinimum.on_faces,
    `CubicPositiveMinimum.local_correct,
    `CubicPositiveMinimum.solve_correct,
    `CubicPositiveMinimum.orthant_charts,
    `CubicPositiveMinimum.orthant_minimum,
    `CubicPositiveMinimum.threshold_correct]
  for k in claims do
    unless env.contains k do throwError "missing declaration {k}"
  let (_, result) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
