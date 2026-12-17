import Mathlib.FieldTheory.Perfect
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! A rational mesh meeting every open sign interval of a finite family of
rational polynomials. A square-free cover of the roots and a Bézout identity
for its derivative give a computable spacing. -/
namespace RationalPolynomialMesh
open Polynomial
abbrev Coeffs := List ℚ

def add : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a, [] => a
  | a::p, b::q => (a+b)::add p q

def mul : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::p, q => add (q.map (a*·)) (0::mul p q)

def pow (p : Coeffs) : ℕ → Coeffs
  | 0 => [1]
  | n+1 => mul (pow p n) p

noncomputable def poly : Coeffs → ℚ[X]
  | [] => 0
  | a::p => C a+X*poly p

theorem poly_add (p q : Coeffs) : poly (add p q)=poly p+poly q := by
  induction p generalizing q with
  | nil => simp [add,poly]
  | cons a p ih =>
    cases q with
    | nil => simp [add,poly]
    | cons b q => simp [add,poly,ih]; ring

theorem poly_scale (a : ℚ) (q : Coeffs) : poly (q.map (a*·))=C a*poly q := by
  induction q with
  | nil => simp [poly]
  | cons b q ih => simp [poly,ih]; ring

theorem poly_mul (p q : Coeffs) : poly (mul p q)=poly p*poly q := by
  induction p with
  | nil => simp [mul,poly]
  | cons a p ih => rw [mul,poly_add,poly_scale]; simp [poly,ih]; ring

theorem poly_pow (p : Coeffs) (k : ℕ) : poly (pow p k)=(poly p)^k := by
  induction k with
  | zero => simp [pow,poly]
  | succ n ih => rw [pow,poly_mul,ih,pow_succ]

theorem represent (p : ℚ[X]) : ∃ q,poly q=p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp; obtain ⟨b,rfl⟩ := hq; exact ⟨add a b,poly_add ..⟩
  | monomial k a =>
    refine ⟨mul [a] (pow [0,1] k),?_⟩
    simp [poly_mul,poly_pow,poly,C_mul_X_pow_eq_monomial]

def zero (p : Coeffs) := p.all (· == 0)

theorem zero_spec (p : Coeffs) : zero p=true ↔ poly p=0 := by
  induction p with
  | nil => simp [zero,poly]
  | cons a p ih =>
    change ((a==0) && zero p)=true ↔ C a+X*poly p=0
    simp only [Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨rfl,h⟩; simp [h]
    · intro h
      have ha := congrArg (Polynomial.eval 0) h
      simp at ha
      simpa [ha] using And.intro ha h

def sub (p q : Coeffs) := add p (q.map ((-1)*·))
def same (p q : Coeffs) := zero (sub p q)
theorem same_spec (p q : Coeffs) : same p q=true ↔ poly p=poly q := by
  unfold same sub; rw [zero_spec,poly_add,poly_scale]; simp [← sub_eq_add_neg,sub_eq_zero]

def coeffDeriv (p : Coeffs) : Coeffs :=
  (p.tail.zipIdx 1).map fun (a,k) => (k:ℚ)*a

private theorem weighted (p : Coeffs) (k : ℕ) :
    poly ((p.zipIdx k).map fun (a,j) => (j:ℚ)*a)=C (k:ℚ)*poly p+X*(poly p).derivative := by
  induction p generalizing k with
  | nil => simp [poly]
  | cons a p ih => simp [List.zipIdx_cons,poly,ih,derivative_add,derivative_mul]; ring

theorem poly_deriv (p : Coeffs) : poly (coeffDeriv p)=(poly p).derivative := by
  cases p with
  | nil => simp [coeffDeriv,poly]
  | cons a p => simp [coeffDeriv,poly,weighted,derivative_add,derivative_mul]

def val (p : Coeffs) (x : ℚ) := p.foldr (fun a t => a+x*t) 0
noncomputable def value (p : Coeffs) (x : ℝ) := (poly p).eval₂ (Rat.castHom ℝ) x
theorem value_cons (a : ℚ) (p : Coeffs) (x : ℝ) : value (a::p) x=(a:ℝ)+x*value p x := by
  simp [value,poly]
theorem val_cast (p : Coeffs) (x : ℚ) : (val p x:ℝ)=value p x := by
  induction p with
  | nil => simp [val,poly,value]
  | cons a p ih =>
    change ((a+x*val p x:ℚ):ℝ)=_
    rw [value_cons,Rat.cast_add,Rat.cast_mul,ih]

theorem value_deriv (p : Coeffs) (x : ℝ) : HasDerivAt (value p) (value (coeffDeriv p) x) x := by
  have h := ((poly p).map (Rat.castHom ℝ)).hasDerivAt x
  simpa only [value,poly_deriv,derivative_map,eval_map] using h

def mass : Coeffs → ℚ
  | [] => 0
  | a::p => |a|+mass p
theorem mass_nonneg (p : Coeffs) : 0 ≤ mass p := by induction p with
  | nil => exact le_rfl
  | cons a p ih => exact add_nonneg (abs_nonneg a) ih

theorem bound (p : Coeffs) {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) : |value p x|≤(mass p:ℝ) := by
  induction p with
  | nil => simp [value,poly,mass]
  | cons a p ih =>
    rw [value_cons]
    have h := abs_add_le (a:ℝ) (x*value p x)
    rw [abs_mul,abs_of_nonneg hx.1] at h
    have h' := mul_le_mul_of_nonneg_right hx.2 (abs_nonneg (value p x))
    change _≤((|a|+mass p:ℚ):ℝ)
    push_cast
    linarith

/-- Searchable data. The product omits identically zero input polynomials. -/
def product (ps : List Coeffs) : Coeffs := ps.foldr (fun p t => if zero p then t else mul p t) [1]
theorem product_nonzero (ps : List Coeffs) : poly (product ps)≠0 := by
  induction ps with
  | nil => simp [poly,product]
  | cons p ps ih =>
    change poly (if zero p then product ps else mul p (product ps))≠0
    split
    · exact ih
    · rename_i hz; rw [poly_mul]; exact mul_ne_zero (fun h => hz ((zero_spec _).2 h)) ih

abbrev Witness := Coeffs × ℕ × Coeffs × Coeffs × Coeffs
def valid (p : Coeffs) (w : Witness) : Bool :=
  let (r,k,q,a,b) := w
  same (mul p q) (pow r k) && same (add (mul a r) (mul b (coeffDeriv r))) [1]

theorem exists_valid (p : Coeffs) (hn : poly p≠0) : ∃ w,valid p w=true := by
  obtain ⟨r,k,hs,_,q,hq⟩ := exists_squarefree_dvd_pow_of_ne_zero hn
  obtain ⟨a,b,hab⟩ := (PerfectField.separable_iff_squarefree.mpr hs : r.Separable)
  obtain ⟨R,rfl⟩ := represent r
  obtain ⟨Q,rfl⟩ := represent q
  obtain ⟨A,rfl⟩ := represent a
  obtain ⟨B,rfl⟩ := represent b
  refine ⟨(R,k,Q,A,B),?_⟩
  simp only [valid,Bool.and_eq_true,same_spec,poly_add,poly_mul,poly_pow,poly_deriv]
  exact ⟨hq.symm,by simpa [poly] using hab⟩


theorem value_mul (p q : Coeffs) (x : ℝ) : value (mul p q) x=value p x*value q x := by
  simp [value,poly_mul]
theorem value_pow (p : Coeffs) (k : ℕ) (x : ℝ) : value (pow p k) x=(value p x)^k := by
  simp [value,poly_pow,eval₂_pow]

theorem root_product (ps : List Coeffs) {p : Coeffs} (hp : p∈ps) (hn : poly p≠0)
    {x : ℝ} (hx : value p x=0) : value (product ps) x=0 := by
  induction ps with
  | nil => cases hp
  | cons a ps ih =>
    change value (if zero a then product ps else mul a (product ps)) x=0
    rcases List.mem_cons.mp hp with rfl|ht
    · rw [if_neg (fun h => hn ((zero_spec _).1 h)),value_mul,hx,zero_mul]
    · split
      · exact ih ht
      · rw [value_mul,ih ht,mul_zero]

theorem root_cover {p : Coeffs} {w : Witness} (h : valid p w=true)
    {x : ℝ} (hx : value p x=0) : value w.1 x=0 := by
  obtain ⟨r,k,q,a,b⟩ := w
  have eq := (same_spec ..).1 (Bool.and_eq_true_iff.mp h).1
  have he := congrArg (fun f : ℚ[X] => f.eval₂ (Rat.castHom ℝ) x) eq
  change value (mul p q) x=value (pow r k) x at he
  rw [value_mul,value_pow,hx,zero_mul] at he
  exact pow_eq_zero he.symm

def resolution (w : Witness) : ℕ :=
  ⌈mass w.2.2.2.2*mass (coeffDeriv (coeffDeriv w.1))⌉₊+1

theorem separate {p : Coeffs} {w : Witness} (h : valid p w=true)
    {x y : ℝ} (hx : 0≤x) (hy : y≤1) (hlt : x<y)
    (h₁ : value w.1 x=0) (h₂ : value w.1 y=0) :
    1/(resolution w:ℝ)<y-x := by
  obtain ⟨r,k,q,a,b⟩ := w
  have bez := (same_spec ..).1 (Bool.and_eq_true_iff.mp h).2
  have he := congrArg (fun f : ℚ[X] => f.eval₂ (Rat.castHom ℝ) x) bez
  have hr : value b x*value (coeffDeriv r) x=1 := by
    change value r x=0 at h₁
    simp only [poly_add,poly_mul,eval₂_add,eval₂_mul] at he
    change value a x*value r x+value b x*value (coeffDeriv r) x=value [1] x at he
    rw [h₁,mul_zero,zero_add,value_cons] at he
    simpa [value,poly] using he
  have cont (u : Coeffs) : Continuous (value u) := continuous_iff_continuousAt.mpr
    (fun t => (value_deriv u t).continuousAt)
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_zero hlt (cont r).continuousOn (h₁.trans h₂.symm)
    (fun t _ => value_deriv r t)
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope (f:=value (coeffDeriv r)) (f':=value (coeffDeriv (coeffDeriv r)))
    hz.1 (cont _).continuousOn (fun t _ => value_deriv _ t)
  rw [hz',zero_sub] at hu'
  have hmul := (div_eq_iff (sub_pos.mpr hz.1).ne').mp hu'.symm
  have hmag := congrArg abs hmul
  rw [abs_neg,abs_mul,abs_of_pos (sub_pos.mpr hz.1)] at hmag
  have hu0 := bound (coeffDeriv (coeffDeriv r)) (x:=u) ⟨hx.trans hu.1.le,hu.2.le.trans (hz.2.le.trans hy)⟩
  have hb := bound b (x:=x) ⟨hx,hlt.le.trans hy⟩
  have hv := congrArg abs hr
  rw [abs_mul,abs_one] at hv
  have hs := mul_le_mul_of_nonneg_right hu0 (sub_nonneg.mpr hz.1.le)
  rw [← hmag] at hs
  have hle := mul_le_mul hb hs (abs_nonneg _) (show 0≤(mass b:ℝ) by exact_mod_cast mass_nonneg b)
  rw [hv] at hle
  let W : Witness := (r,k,q,a,b)
  have hD : mass b*mass (coeffDeriv (coeffDeriv r))<(resolution W:ℚ) := by
    change _<((⌈_⌉₊+1:ℕ):ℚ)
    push_cast
    linarith only [Nat.le_ceil (mass b*mass (coeffDeriv (coeffDeriv r)))]
  have hD' : (mass b:ℝ)*(mass (coeffDeriv (coeffDeriv r)):ℝ)<(resolution W:ℝ) := by exact_mod_cast hD
  have dp : 0<(resolution W:ℝ) := by
    exact lt_of_le_of_lt (mul_nonneg (by exact_mod_cast mass_nonneg b)
      (by exact_mod_cast mass_nonneg (coeffDeriv (coeffDeriv r)))) hD'
  apply (div_lt_iff₀ dp).2
  have dist := mul_lt_mul_of_pos_right hD' (sub_pos.mpr hlt)
  have mpos : 0≤(mass b:ℝ)*(mass (coeffDeriv (coeffDeriv r)):ℝ) := by
    exact_mod_cast mul_nonneg (mass_nonneg b) (mass_nonneg _)
  have dist' := mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2.le x) mpos
  linarith only [hle,dist,dist',show (mass b:ℝ)*(mass (coeffDeriv (coeffDeriv r)):ℝ)*(z-x)=
    (mass b:ℝ)*((mass (coeffDeriv (coeffDeriv r)):ℝ)*(z-x)) by ring,
    mul_comm (y-x) (resolution W:ℝ)]

def witness (ps : List Coeffs) := Encodable.choose (exists_valid (product ps) (product_nonzero ps))
def size (ps : List Coeffs) := resolution (witness ps)
theorem size_pos (ps : List Coeffs) : 0<size ps := Nat.succ_pos _

/-- Every nonroot in the open unit interval has a rational grid point on the
same side of every root of the entire family. -/
theorem sample (ps : List Coeffs) {x : ℝ} (hx : x∈Set.Ico (0:ℝ) 1)
    (hx' : value (witness ps).1 x≠0) :
    ∃ i : Fin (size ps+1),∀ p∈ps,
      (0≤value p x ↔ 0≤val p ((i.val:ℚ)/size ps)) := by
  let D := size ps
  have hD : 0<(D:ℝ) := by exact_mod_cast size_pos ps
  let k := ⌊x*D⌋₊
  have kD : k<D := (Nat.floor_lt (mul_nonneg hx.1 hD.le)).mpr (by simpa using mul_lt_mul_of_pos_right hx.2 hD)
  let l : ℝ := k/D
  let r : ℝ := ((k:ℝ)+1)/D
  have hl : l≤x := (div_le_iff₀ hD).2 (Nat.floor_le (mul_nonneg hx.1 hD.le))
  have hh : x<r := (lt_div_iff₀ hD).2 (Nat.lt_floor_add_one _)
  have hl0 : 0≤l := by dsimp [l]; positivity
  have hr1 : r≤1 := (div_le_one hD).2 (by exact_mod_cast Nat.succ_le_of_lt kD)
  let w := witness ps
  have hw : valid (product ps) w=true := Encodable.choose_spec (exists_valid _ (product_nonzero ps))
  have unique (u v : ℝ) (hu : l≤u) (hv : v≤r) (huv : u<v)
      (h₁ : value w.1 u=0) (h₂ : value w.1 v=0) : False := by
    have hsep := separate hw (hl0.trans hu) (hv.trans hr1) huv h₁ h₂
    change 1/(D:ℝ)<v-u at hsep
    have width : r-l=1/(D:ℝ) := by dsimp [r,l]; ring
    linarith
  have side : (∀ u∈Set.Icc l x,value w.1 u≠0) ∨ (∀ u∈Set.Icc x r,value w.1 u≠0) := by
    by_contra! contra
    obtain ⟨⟨u,hu,hu'⟩,v,hv,hv'⟩ := contra
    have hux : u<x := lt_of_le_of_ne hu.2 (fun e => hx' (e ▸ hu'))
    exact unique u v hu.1 hv.2 (hux.trans_le hv.1) hu' hv'
  have signs {p : Coeffs} (hp : p∈ps) {a b : ℝ} (hab : a≤b)
      (no : ∀ u∈Set.Icc a b,value w.1 u≠0) : 0≤value p a ↔ 0≤value p b := by
    by_cases hz : poly p=0
    · simp [value,hz]
    have cont : ContinuousOn (value p) (Set.Icc a b) := (continuous_iff_continuousAt.mpr fun t => (value_deriv p t).continuousAt).continuousOn
    have exclude : ¬0∈value p '' Set.Icc a b := by
      rintro ⟨u,hu,hpu⟩
      exact no u hu (root_cover hw (root_product ps hp hz hpu))
    constructor
    · intro ha; by_contra! hb
      exact exclude (intermediate_value_Icc' hab cont ⟨hb.le,ha⟩)
    · intro hb; by_contra! ha
      exact exclude (intermediate_value_Icc hab cont ⟨ha.le,hb⟩)
  rcases side with left|right
  · refine ⟨⟨k,by omega⟩,fun p hp => ?_⟩
    have hs := (signs hp hl left).symm
    have eq : l=(((k:ℚ)/D:ℚ):ℝ) := by simp [l]
    rw [eq,← val_cast] at hs
    exact_mod_cast hs
  · refine ⟨⟨k+1,by omega⟩,fun p hp => ?_⟩
    have hs := signs hp hh.le right
    have eq : r=(((k+1:ℕ):ℚ)/D:ℚ) := by simp [r]
    rw [eq,← val_cast] at hs
    exact_mod_cast hs


/-- Removing finitely many algebraic parameters leaves a dense set of rational
samples. Endpoints follow by continuity from the interior. -/
theorem nonnegative_on_interval (ps : List Coeffs) (g : ℝ → ℝ) (hg : Continuous g)
    {r : ℝ} (hr : r∈Set.Icc (0:ℝ) 1)
    (h : ∀ q : ℚ,q∈Set.Ioo (0:ℚ) 1 → value (witness ps).1 (q:ℝ)≠0 → 0≤g q) : 0≤g r := by
  classical
  let w := witness ps
  have hw : valid (product ps) w=true := Encodable.choose_spec (exists_valid _ (product_nonzero ps))
  have hn : poly w.1≠0 := by
    obtain ⟨R,k,q,a,b⟩ := w
    intro hz
    have hb := (same_spec ..).1 (Bool.and_eq_true_iff.mp hw).2
    simp [poly_add,poly_mul,poly_deriv,hz,poly] at hb
  let P := (poly w.1).map (Rat.castHom ℝ)
  have hP : P≠0 := fun he => hn ((Polynomial.map_eq_zero_iff (Rat.castHom ℝ).injective).mp he)
  let Z := {x : ℝ | P.IsRoot x}
  have fin : Z.Finite := Polynomial.finite_setOf_isRoot hP
  have interior (x : ℝ) (hxi : x∈Set.Ioo (0:ℝ) 1) : 0≤g x := by
    by_contra! neg
    let U := Set.Ioo (0:ℝ) 1 ∩ {t | g t<0}
    have op : IsOpen U := isOpen_Ioo.inter (isOpen_lt hg continuous_const)
    have mem : x∈U := ⟨hxi,neg⟩
    have inf : U.Infinite := infinite_of_mem_nhds x (op.mem_nhds mem)
    have ne : (U\Z).Nonempty := Set.not_subset_iff_exists_mem_not_mem.mp (fun hh => inf (fin.subset hh))
    obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open (op.sdiff fin.isClosed) ne
    have qI : q∈Set.Ioo (0:ℚ) 1 := ⟨by exact_mod_cast hq.1.1.1,by exact_mod_cast hq.1.1.2⟩
    have nr : value w.1 (q:ℝ)≠0 := by
      intro hh; apply hq.2
      change P.eval (q:ℝ)=0; simpa [P,value,Polynomial.eval_map] using hh
    exact (not_lt_of_ge (h q qI nr)) hq.1.2
  have cl : closure (Set.Ioo (0:ℝ) 1)⊆{x | 0≤g x} :=
    (isClosed_le continuous_const hg).closure_subset_iff.mpr (fun x hx => interior x hx)
  apply cl; rwa [closure_Ioo (by norm_num : (0:ℝ)≠1)]

end RationalPolynomialMesh
