import CubicQuarticPenalty
import CubicRealSublevel
import CubicRationalComponentHeight

namespace CubicPinnedQuartics
open CubicDeformedBox CubicMomentRows CubicPenaltyLimit CubicComponentHeight CubicQuadraticConstraints
open scoped BigOperators
variable {n : ℕ}

def Quartic (q : Terms n) := ∀ s∈q,degree s.2≤4
def equation (i : Fin n) (r : ℚ) : Terms n := [(r.den,axis i 1),(-r.num,0)]
def pin (q : Terms n) (i : Fin n) (r : ℚ) := q++multiply (equation i r) (equation i r)

theorem equation_eval (i : Fin n) (r : ℚ) (x : V n) :
    eval (equation i r) x=(r.den:ℝ)*(x i-(r:ℝ)) := by
  have num : (r.num:ℝ)=(r:ℝ)*(r.den:ℝ) := by exact_mod_cast (div_eq_iff (by exact_mod_cast r.den_nz : (r.den:ℚ)≠0)).mp r.num_div_den
  simp [equation,eval,power_axis,show power (0:Exponent n) x=1 by simp [power],num]; ring

theorem pin_eval (q : Terms n) (i : Fin n) (r : ℚ) (x : V n) :
    eval (pin q i r) x=eval q x+((r.den:ℝ)*(x i-r))^2 := by
  change eval (q++_) x=_
  rw [show ∀ p q : Terms n,eval (p++q) x=eval p x+eval q x by intros; simp [eval],multiply_eval,equation_eval,pow_two]

theorem pin_zero (q : Terms n) (i : Fin n) (r : ℚ) (x : V n) (nn : 0≤eval q x) :
    eval (pin q i r) x=0 ↔ eval q x=0 ∧ x i=(r:ℝ) := by
  rw [pin_eval]; have d : (r.den:ℝ)≠0 := by exact_mod_cast r.den_nz
  constructor
  · intro h
    have sq := sq_nonneg ((r.den:ℝ)*(x i-r))
    have e : ((r.den:ℝ)*(x i-r))^2=0 := by linarith
    refine ⟨by linarith,sub_eq_zero.mp ((mul_eq_zero.mp (pow_eq_zero e)).resolve_left d)⟩
  · rintro ⟨e,z⟩; simp [e,z]

theorem pin_degree (q : Terms n) (h : Quartic q) (i : Fin n) (r : ℚ) : Quartic (pin q i r) := by
  have one {t} (v : t∈equation i r) : degree t.2≤1 := by
    rcases List.mem_cons.mp v with e|v
    · rw [e]; simp [degree_axis]
    · obtain rfl := List.mem_singleton.mp v; simp [degree]
  intro s hs; rcases List.mem_append.mp hs with m|m
  · exact h _ m
  · obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp m; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    change degree (u.2+w.2)≤4; rw [degree_add]; have := one hu; have := one hw; omega

theorem pin_mass (q : Terms n) (i : Fin n) (r : ℚ) (S B : ℕ) (m : weight q≤(2:ℤ)^S) (lo : 0≤r) (hi : r≤1)
    (den : (r.den:ℤ)≤(2:ℤ)^B) : weight (pin q i r)≤(2:ℤ)^(S+2*B+3) := by
  have e : (r.num:ℚ)=r*r.den := (div_eq_iff (by exact_mod_cast r.den_nz : (r.den:ℚ)≠0)).mp r.num_div_den
  have nn : 0≤r.num := by exact_mod_cast (show (0:ℚ)≤r.num by rw [e]; positivity)
  have nd : r.num≤(r.den:ℤ) := by
    have nd : (r.num:ℚ)≤(r.den:ℚ) := e.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℚ) r.den))
    exact_mod_cast nd
  have h : weight (equation i r)≤2*(2:ℤ)^B := by simp [equation,weight,abs_of_nonneg nn]; omega
  have sq := mul_le_mul h h (weight_nonneg _) (by positivity)
  have total : weight (pin q i r)=weight q+weight (equation i r)*weight (equation i r) := by
    unfold pin; rw [show ∀ a b : Terms n,weight (a++b)=weight a+weight b by intros; simp [weight],multiply_mass]
  rw [total,Nat.mul_comm 2 B,pow_add,pow_add,pow_mul]; norm_num
  have a := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=S)
  have b := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=B)
  nlinarith only [m,sq,a,b,mul_le_mul_of_nonneg_right a (sq_nonneg ((2:ℤ)^B)),
    mul_le_mul_of_nonneg_left (one_le_pow₀ b (n:=2)) (by positivity : 0≤(2:ℤ)^S)]

def denBits (S : ℕ) := let D:=2*20^4; D*(D+S+6)+1

theorem coordinate_cap (q : Terms n) (r : n≤4) (i : Fin n) (S : ℕ) (sq : weight q≤(2:ℤ)^S) :
    CubicQuarticPenalty.gapCap (coordinate i) q≤(2:ℤ)^denBits S := by
  let D:=Fintype.card (CubicQuarticPenalty.I n)
  have count : Fintype.card (Id n)≤(CubicMomentRows.bound n+1)^n := by apply (Fintype.card_subtype_le _).trans; simp
  have base : CubicMomentRows.bound n+1≤20 := by unfold CubicMomentRows.bound; omega
  have upper := count.trans ((Nat.pow_le_pow_left base n).trans (Nat.pow_le_pow_right (by decide : 0<20) r))
  have d : D≤2*20^4 := by simp only [D,CubicQuarticPenalty.I,Fintype.card_sum,two_mul]; omega
  have w : weight (coordinate i)=1 := by simp [coordinate,weight]
  have p : 0≤2+6*weight (coordinate i)+8*weight q := by have := weight_nonneg q; omega
  have h : 2+6*weight (coordinate i)+8*weight q≤(2:ℤ)^(S+4) := by rw [w,pow_add]; norm_num; have := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=S); omega
  have b := CubicRealSublevel.determinant_bits (CubicQuarticPenalty.I n) _ _ p h
  change CubicQuarticPenalty.gapCap (coordinate i) q+1≤(2:ℤ)^(D*(D+(S+4)+2)+1) at b
  exact (by omega : CubicQuarticPenalty.gapCap (coordinate i) q≤_).trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2)
    (Nat.add_le_add_right (Nat.mul_le_mul d (by omega : D+(S+4)+2≤2*20^4+S+6)) 1))

theorem minimum_den (q : Terms n) (r : n≤4) (dq : Quartic q) (S : ℕ) (sq : weight q≤(2:ℤ)^S)
    (K : Set (V n)) (closed : IsClosed K) (x : V n) (hx : x∈box n ∩ K) (z : eval q x=0)
    (nn : ∀ v∈box n ∩ K,0≤eval q v) (away : ∀ v∈box n ∩ K,eval q v=0 → v∈interior K)
    (i : Fin n) (best : ∀ v∈box n ∩ K,eval q v=0 → x i≤v i) (v : ℚ) (eq : (v:ℝ)=x i) :
    (v.den:ℤ)≤(2:ℤ)^denBits S := by
  obtain ⟨F,ne,bd,root⟩ := CubicQuarticPenalty.component_root (coordinate i) q (coordinate_degree i) dq K closed x hx z nn away
    (fun u hu ze => by simpa only [coordinate_eval] using best u hu ze)
  rw [coordinate_eval,←eq] at root
  apply (CubicRationalComponentHeight.denominator_bound F ne _ bd v root).trans
  exact coordinate_cap q r i S sq

end CubicPinnedQuartics
