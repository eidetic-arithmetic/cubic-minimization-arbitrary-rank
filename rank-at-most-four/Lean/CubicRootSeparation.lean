import CubicCellBitBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace CubicRootSeparation
open Polynomial Matrix
open scoped NNReal

/-- A polynomial of positive degree has a leading coefficient and all its lower
coefficients, including any zeros. -/
structure Input (k : ℕ) where
  top : ℤ
  lower : Fin (k+1) → ℤ

def value {k} (p : Input k) (x : ℝ) := (p.top:ℝ)*x^(k+1)+∑ i,(p.lower i:ℝ)*x^i.val

def companion {k} (p : Input k) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ := fun i j =>
  if i.val=k then -(p.lower j) else if j.val=i.val+1 then p.top else 0

theorem companion_eval {k} (p : Input k) (x : ℝ) (hx : value p x=0) (i : Fin (k+1)) :
    (∑ j,((companion p i j:ℤ):ℝ)*x^j.val)=(p.top:ℝ)*x*x^i.val := by
  by_cases h : i.val=k
  · simp only [companion,h,if_true,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
    unfold value at hx; rw [pow_succ] at hx; linear_combination -hx
  · let j : Fin (k+1) := ⟨i.val+1,by have := i.isLt; omega⟩
    have eq (l : Fin (k+1)) : l.val=i.val+1 ↔ l=j := by simp [j,Fin.ext_iff]
    simp only [companion,h,if_false,eq,apply_ite Int.cast,Int.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    dsimp [j]; rw [pow_succ]; ring

def difference {k l} (p : Input k) (q : Input l) :
    Matrix (Fin (k+1) × Fin (l+1)) (Fin (k+1) × Fin (l+1)) ℤ := fun i j =>
  (if i.2=j.2 then q.top*companion p i.1 j.1 else 0)-
  (if i.1=j.1 then p.top*companion q i.2 j.2 else 0)

theorem difference_eval {k l} (p : Input k) (q : Input l) (x y : ℝ)
    (hx : value p x=0) (hy : value q y=0) :
    let M := (difference p q).map (Int.castRingHom ℝ)
    let v := fun i : Fin (k+1) × Fin (l+1) => x^i.1.val*y^i.2.val
    M.mulVec v = ((p.top:ℝ)*q.top*(x-y)) • v := by
  dsimp only
  ext ⟨i,j⟩
  change (∑ t : Fin (k+1) × Fin (l+1),((difference p q (i,j) t:ℤ):ℝ)*(x^t.1.val*y^t.2.val))=_
  simp only [Fintype.sum_prod_type,difference,Int.cast_sub,apply_ite Int.cast,Int.cast_mul,Int.cast_zero,
    sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have e₁ : (∑ a : Fin (k+1),(q.top:ℝ)*companion p i a*(x^a.val*y^j.val))=
      (q.top:ℝ)*((p.top:ℝ)*x*x^i.val)*y^j.val := by
    rw [←companion_eval p x hx,Finset.mul_sum,Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  have e₂ : (∑ b : Fin (l+1),(p.top:ℝ)*companion q j b*(x^i.val*y^b.val))=
      (p.top:ℝ)*((q.top:ℝ)*y*y^j.val)*x^i.val := by
    rw [←companion_eval q y hy,Finset.mul_sum,Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Pi.smul_apply,smul_eq_mul]
  rw [e₁,e₂]; ring

theorem spectral_root {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (z : ℝ) (v : ι → ℝ) (vn : v≠0) (eq : (A.map (Int.castRingHom ℝ)).mulVec v=z • v) :
    (A.charpoly.map (Int.castRingHom ℝ)).IsRoot z := by
  let M := A.map (Int.castRingHom ℝ)
  rw [←Matrix.charpoly_map]
  change (Polynomial.evalRingHom z) M.charmatrix.det=0
  rw [RingHom.map_det]
  have me : M.charmatrix.map (Polynomial.evalRingHom z) = Matrix.diagonal (fun _ => z)-M := by
    ext i j
    by_cases h : i=j
    · subst j; simp
    · simp [h,Matrix.diagonal_apply]
  change (M.charmatrix.map (Polynomial.evalRingHom z)).det=0
  rw [me]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,vn,?_⟩
  rw [Matrix.sub_mulVec,sub_eq_zero]
  change _=(A.map (Int.castRingHom ℝ)).mulVec v
  rw [eq]; ext i; rw [Matrix.mulVec_diagonal]; rfl

/-- The characteristic polynomial of an integral m-square matrix has every
coefficient bounded by m! (1+H)^m when the entries have magnitude at most H. -/
theorem characteristic_height {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (H : ℤ) (hn : 0≤H) (bound : ∀ i j,|A i j|≤H) (k : ℕ) :
    |A.charpoly.coeff k|≤((Fintype.card ι).factorial:ℤ)*(1+H)^(Fintype.card ι) := by
  classical
  have prod (σ : Equiv.Perm ι) (s : Finset ι) (d : ℕ) :
      |(∏ i∈s,A.charmatrix (σ i) i).coeff d|≤(1+H)^s.card := by
    induction s using Finset.induction_on generalizing d with
    | empty => simp [coeff_one]; split <;> norm_num
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.card_insert_of_not_mem hi,pow_succ]
      let P := ∏ i∈s,A.charmatrix (σ i) i
      have pc : |(C (A (σ i) i)*P).coeff d|≤H*(1+H)^s.card := by
        rw [coeff_C_mul,abs_mul]
        exact mul_le_mul (bound ..) (ih d) (abs_nonneg _) hn
      by_cases e : σ i=i
      · rw [e,Matrix.charmatrix_apply_eq,sub_mul,coeff_sub]
        have hx : |(X*P).coeff d|≤(1+H)^s.card := by
          cases d with
          | zero => simp; positivity
          | succ d => rw [coeff_X_mul]; exact ih d
        rw [e] at pc
        exact (abs_sub _ _).trans (by nlinarith only [hx,pc])
      · rw [Matrix.charmatrix_apply_ne _ _ _ e,neg_mul,coeff_neg,abs_neg]
        have t : (0:ℤ)≤(1+H)^s.card := by positivity
        exact pc.trans (by nlinarith only [t])
  rw [Matrix.charpoly,Matrix.det_apply,finset_sum_coeff]
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, |((Equiv.Perm.sign σ) • ∏ i,A.charmatrix (σ i) i).coeff k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι,(1+H)^(Fintype.card ι) := by
      apply Finset.sum_le_sum; intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simpa [h] using prod σ Finset.univ k
    _ = _ := by simp [Fintype.card_perm]

/-- Cauchy's reciprocal bound after discarding any zero roots, in terms of
the ordinary integer coefficient height. -/
theorem small_root (p : ℤ[X]) (pn : p≠0) (H : ℤ) (hn : 0≤H) (bd : ∀ i,|p.coeff i|≤H)
    (x : ℝ) (xn : x≠0) (hx : (p.map (Int.castRingHom ℝ)).IsRoot x) :
    1/((H:ℝ)+1) < |x| := by
  let R := p.map (Int.castRingHom ℝ)
  let Q := R.reverse
  have rn : R≠0 := (Polynomial.map_ne_zero_iff (f:=Int.castRingHom ℝ) (Int.cast_injective (α:=ℝ))).mpr pn
  have qn : Q≠0 := fun e => rn (reverse_eq_zero.mp e)
  have cf (i) : ∃ z : ℤ,Q.coeff i=(z:ℝ) ∧ |z|≤H := by
    exact ⟨p.coeff (revAt R.natDegree i),by simp [Q,R,coeff_reverse],bd _⟩
  have hi : (0:ℝ)≤H := by exact_mod_cast hn
  let cap : ℝ≥0 := ⟨H,hi⟩
  have low : 1≤‖Q.leadingCoeff‖₊ := by
    obtain ⟨z,eq,_⟩ := cf Q.natDegree
    change Q.leadingCoeff=(z:ℝ) at eq
    have zn : z≠0 := fun e => leadingCoeff_ne_zero.mpr qn (by simp [eq,e])
    rw [eq,←NNReal.coe_le_coe]; change (1:ℝ)≤|(z:ℝ)|; exact_mod_cast Int.one_le_abs zn
  have hs : (Finset.range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊)≤cap := by
    apply Finset.sup_le; intro i _
    obtain ⟨z,eq,zb⟩ := cf i; rw [eq,←NNReal.coe_le_coe]; change |(z:ℝ)|≤(H:ℝ); exact_mod_cast zb
  have cg : Q.cauchyBound≤cap+1 := by
    unfold cauchyBound; apply add_le_add_right
    exact (div_le_self (zero_le _) low).trans hs
  have cgr : (Q.cauchyBound:ℝ)≤(H:ℝ)+1 := cg
  have p0 : (0:ℝ)<Q.cauchyBound := by exact_mod_cast zero_lt_one.trans_le (one_le_cauchyBound Q)
  have h := (CubicCellBitBounds.root_bounds R rn x hx xn).1
  exact (one_div_le_one_div_of_le p0 cgr).trans_lt (by simpa [Q,one_div] using h)

theorem separation {k l} (p : Input k) (q : Input l) (x y : ℝ)
    (pn : p.top≠0) (qn : q.top≠0) (hx : value p x=0) (hy : value q y=0) (ne : x≠y) :
    let D := ((difference p q).charpoly.map (Int.castRingHom ℝ)).reverse
    (D.cauchyBound:ℝ)⁻¹ / (|(p.top:ℝ)| * |(q.top:ℝ)|) < |x-y| := by
  intro D
  let v := fun i : Fin (k+1) × Fin (l+1) => x^i.1.val*y^i.2.val
  have vn : v≠0 := by intro e; have h := congrFun e (0,0); simp [v] at h
  let z := (p.top:ℝ)*q.top*(x-y)
  have root := spectral_root (difference p q) z v vn (difference_eval p q x y hx hy)
  have pp : (p.top:ℝ)≠0 := by exact_mod_cast pn
  have qq : (q.top:ℝ)≠0 := by exact_mod_cast qn
  have low := (CubicCellBitBounds.root_bounds _
    ((Matrix.charpoly_monic _).map _).ne_zero z root (mul_ne_zero (mul_ne_zero pp qq) (sub_ne_zero.mpr ne))).1
  apply (div_lt_iff₀ (mul_pos (abs_pos.mpr pp) (abs_pos.mpr qq))).mpr
  simpa only [D,z,abs_mul,mul_comm |x-y|] using low

def Fits {k} (p : Input k) (H : ℤ) := |p.top|≤H ∧ ∀ i,|p.lower i|≤H

private theorem companion_bound {k} {p : Input k} {H : ℤ} (h : Fits p H) (i j) :
    |companion p i j|≤H := by
  unfold companion; split
  · simpa using h.2 j
  · split
    · exact h.1
    · simpa using (abs_nonneg p.top).trans h.1

theorem difference_bound {k l} {p : Input k} {q : Input l} {H : ℤ}
    (hp : Fits p H) (hq : Fits q H) (i j) : |difference p q i j|≤2*H^2 := by
  have hn := (abs_nonneg p.top).trans hp.1
  have h (a b : ℤ) (e : Prop) [Decidable e] (ha : |a|≤H) (hb : |b|≤H) :
      |if e then a*b else 0|≤H^2 := by
    split
    · rw [abs_mul,pow_two]; exact mul_le_mul ha hb (abs_nonneg _) hn
    · simp [sq_nonneg]
  have h₁ := h q.top (companion p i.1 j.1) (i.2=j.2) hq.1 (companion_bound hp _ _)
  have h₂ := h p.top (companion q i.2 j.2) (i.1=j.1) hp.1 (companion_bound hq _ _)
  simpa only [two_mul] using (abs_sub _ _).trans (add_le_add h₁ h₂)

theorem height_separation {k l} (p : Input k) (q : Input l) (x y : ℝ) (H : ℤ)
    (pn : p.top≠0) (qn : q.top≠0) (hp : Fits p H) (hq : Fits q H)
    (hx : value p x=0) (hy : value q y=0) (ne : x≠y) :
    let m := (k+1)*(l+1)
    1/((H:ℝ)^2*((m.factorial:ℝ)*(1+2*(H:ℝ)^2)^m+1)) < |x-y| := by
  intro m
  let A := difference p q
  let v := fun i : Fin (k+1) × Fin (l+1) => x^i.1.val*y^i.2.val
  have vn : v≠0 := by intro e; have h := congrFun e (0,0); simp [v] at h
  let z := (p.top:ℝ)*q.top*(x-y)
  have root := spectral_root A z v vn (difference_eval p q x y hx hy)
  have pp : (p.top:ℝ)≠0 := by exact_mod_cast pn
  have qq : (q.top:ℝ)≠0 := by exact_mod_cast qn
  let M : ℤ := (m.factorial:ℤ)*(1+2*H^2)^m
  have mm : 0≤M := by dsimp [M]; positivity
  have width (i) : |A.charpoly.coeff i|≤M := by
    simpa [A,M,m,Fintype.card_prod,Fintype.card_fin] using
      characteristic_height (difference p q) (2*H^2) (by positivity) (difference_bound hp hq) i
  have low := small_root A.charpoly A.charpoly_monic.ne_zero M mm width z
    (mul_ne_zero (mul_ne_zero pp qq) (sub_ne_zero.mpr ne)) root
  have top : |(p.top:ℝ)| * |(q.top:ℝ)|≤(H:ℝ)^2 := by
    exact_mod_cast (show |p.top| * |q.top|≤H^2 by rw [pow_two]; exact mul_le_mul hp.1 hq.1 (abs_nonneg _) ((abs_nonneg _).trans hp.1))
  have hl : 1/((M:ℝ)+1)<(H:ℝ)^2*|x-y| := by
    exact low.trans_le (by dsimp [z]; rw [abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_right top (abs_nonneg _))
  have hn : 0<H := (abs_pos.mpr pn).trans_le hp.1
  have Hpos : (0:ℝ)<H := by exact_mod_cast hn
  have lim := (div_lt_iff₀ (show (0:ℝ)<(M:ℝ)+1 by exact_mod_cast (show (0:ℤ)<M+1 by omega))).mp hl
  change 1/((H:ℝ)^2*((m.factorial:ℝ)*(1+2*(H:ℝ)^2)^m+1)) < _
  apply (div_lt_iff₀ (by positivity)).mpr
  dsimp [M] at lim; push_cast at lim; nlinarith only [lim]

/-- A binary bound uniform over pairs of cubics, quartics and lower degrees.
It applies to any two distinct real roots, also when other roots coincide. -/
theorem quartic_gap {k l} (p : Input k) (q : Input l) (x y : ℝ) (S : ℕ)
    (kp : k+1≤4) (lq : l+1≤4) (pn : p.top≠0) (qn : q.top≠0)
    (hp : Fits p ((2:ℤ)^S)) (hq : Fits q ((2:ℤ)^S))
    (hx : value p x=0) (hy : value q y=0) (ne : x≠y) :
    1/(2:ℝ)^(34*S+97) < |x-y| := by
  let m := (k+1)*(l+1)
  have cap : m≤16 := Nat.mul_le_mul kp lq
  let H : ℝ := 2^S
  have h1 : 1≤H := one_le_pow₀ (by norm_num)
  have hs : H^2=(2:ℝ)^(2*S) := by rw [Nat.mul_comm,pow_mul]
  have base : 1+2*H^2≤(2:ℝ)^(2*S+2) := by
    rw [pow_add,←hs]; nlinarith [sq_nonneg (H-1)]
  have prod : (1+2*H^2)^m≤(2:ℝ)^(32*S+32) := by
    calc
      _ ≤ ((2:ℝ)^(2*S+2))^m := pow_le_pow_left₀ (by positivity) base _
      _ ≤ ((2:ℝ)^(2*S+2))^16 := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) cap
      _ = _ := by rw [←pow_mul]; congr 1; omega
  have fact : (m.factorial:ℝ)≤2^64 := by
    have fm := Nat.factorial_le cap
    have t : (16:ℕ).factorial≤2^64 := by norm_num [Nat.factorial]
    exact_mod_cast fm.trans t
  have pr : (m.factorial:ℝ)*(1+2*H^2)^m≤2^(32*S+96) := by
    calc
      _ ≤ (2:ℝ)^64*2^(32*S+32) := mul_le_mul fact prod (by positivity) (by positivity)
      _ = _ := by rw [←pow_add]; congr 1; omega
  have pd : H^2*((m.factorial:ℝ)*(1+2*H^2)^m+1)≤2^(34*S+97) := by
    have one : 1≤(2:ℝ)^(32*S+96) := one_le_pow₀ (by norm_num)
    have add : (m.factorial:ℝ)*(1+2*H^2)^m+1≤2^(32*S+96+1) := by
      calc
        _ ≤ 2^(32*S+96)+2^(32*S+96) := add_le_add pr one
        _ = _ := by rw [pow_succ (2:ℝ) (32*S+96)]; ring
    calc
      _ ≤ H^2*(2:ℝ)^(32*S+96+1) := mul_le_mul_of_nonneg_left add (sq_nonneg _)
      _ = _ := by rw [hs,←pow_add]; congr 1; omega
  have sep := height_separation p q x y ((2:ℤ)^S) pn qn hp hq hx hy ne
  apply (one_div_le_one_div_of_le (by dsimp [H]; positivity) pd).trans_lt
  simpa only [Int.cast_pow,Int.cast_ofNat,H,m] using sep

open OneRecessionDirection

/-- Sum of the stored binary widths of numerators and positive denominators. -/
def inputBits {n} (a : Fin n → ℚ) :=
  (∑ i,(a i).num.natAbs.size) + ∑ i,(a i).den.size

theorem cleared_bits {n} (a : Fin n → ℚ) (i : Fin n) :
    |integral a i| ≤ (2:ℤ)^(inputBits a) := by
  let T := Finset.univ.erase i
  have num : (a i).num.natAbs ≤ 2^(∑ j,(a j).num.natAbs.size) :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide)
      (Finset.single_le_sum (fun j _ => Nat.zero_le ((a j).num.natAbs.size)) (Finset.mem_univ i)))
  have den : (∏ j ∈ T,(a j).den) ≤ 2^(∑ j,(a j).den.size) := by
    calc
      _ ≤ ∏ j ∈ T,2^(a j).den.size := Finset.prod_le_prod' fun j _ => (Nat.lt_size_self _).le
      _ = 2^(∑ j ∈ T,(a j).den.size) := Finset.prod_pow_eq_pow_sum ..
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Finset.sum_le_sum_of_subset (Finset.subset_univ T))
  rw [integral,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),←Int.natCast_natAbs,inputBits,pow_add]
  exact_mod_cast Nat.mul_le_mul num den

def clear {k : ℕ} (a : Fin (k+2) → ℚ) : Input k :=
  ⟨integral a 0,fun i => integral a i.succ⟩

def rationalValue {k : ℕ} (a : Fin (k+2) → ℚ) (x : ℝ) :=
  (a 0:ℝ)*x^(k+1)+∑ i : Fin (k+1),(a i.succ:ℝ)*x^i.val

theorem clear_value {k : ℕ} (a : Fin (k+2) → ℚ) (x : ℝ) :
    value (clear a) x=(denominator a:ℝ)*rationalValue a x := by
  have eq (i) : (integral a i:ℝ)=(a i:ℝ)*(denominator a:ℝ) := by exact_mod_cast integral_eq a i
  simp only [value,clear,rationalValue,eq,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl; intros; ring

/-- Separation charged directly to raw rational coefficient fields. The top
coefficient is stored at zero and lower coefficients in increasing order after it. -/
theorem quartic_rational_gap {k l : ℕ} (a : Fin (k+2) → ℚ) (b : Fin (l+2) → ℚ)
    (x y : ℝ) (ka : k+1≤4) (lb : l+1≤4) (an : a 0≠0) (bn : b 0≠0)
    (hx : rationalValue a x=0) (hy : rationalValue b y=0) (ne : x≠y) :
    1/(2:ℝ)^(34*max (inputBits a) (inputBits b)+97) < |x-y| := by
  let S := max (inputBits a) (inputBits b)
  have fits {j} (c : Fin (j+2) → ℚ) (h : inputBits c≤S) : Fits (clear c) ((2:ℤ)^S) := by
    have le (i) := (cleared_bits c i).trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) h)
    exact ⟨le 0,fun i => le i.succ⟩
  apply quartic_gap (clear a) (clear b) x y S ka lb (integral_ne an) (integral_ne bn)
    (fits a (le_max_left ..)) (fits b (le_max_right ..)) _ _ ne
  · rw [clear_value,hx,mul_zero]
  · rw [clear_value,hy,mul_zero]

end CubicRootSeparation

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicRootSeparation.companion_eval,
    `CubicRootSeparation.difference_eval,
    `CubicRootSeparation.spectral_root,
    `CubicRootSeparation.characteristic_height,
    `CubicRootSeparation.small_root,
    `CubicRootSeparation.separation,
    `CubicRootSeparation.difference_bound,
    `CubicRootSeparation.height_separation,
    `CubicRootSeparation.quartic_gap,
    `CubicRootSeparation.cleared_bits,
    `CubicRootSeparation.clear_value,
    `CubicRootSeparation.quartic_rational_gap]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
