import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Adjacent
noncomputable section
open Real
set_option maxHeartbeats 1800000

/-- Four simultaneous evaluations in the integral order ℤ[√2,√3]. -/
def emb (p q r s : ℤ) (x y : ℝ) : ℝ :=
  p + q*x + r*y + s*x*y

def Integral4 (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ p q r s, ∀ x y : ℝ, x^2 = 2 → y^2 = 3 → f x y = emb p q r s x y

theorem Integral4.mul {f g} (hf : Integral4 f) (hg : Integral4 g) :
    Integral4 fun x y => f x y * g x y := by
  obtain ⟨a,b,c,d,h⟩ := hf
  obtain ⟨e,f',g',i,k⟩ := hg
  refine ⟨a*e+2*b*f'+3*c*g'+6*d*i, a*f'+b*e+3*c*i+3*d*g',
    a*g'+c*e+2*b*i+2*d*f',a*i+d*e+b*g'+c*f',?_⟩
  intro x y hx hy
  dsimp only
  rw [h x y hx hy,k x y hx hy]
  unfold emb
  push_cast
  ring_nf
  simp only [hx,hy]
  ring

theorem Integral4.pow {f} (hf : Integral4 f) (n : ℕ) :
    Integral4 fun x y => f x y ^ n := by
  induction n with
  | zero => exact ⟨1,0,0,0,by intros; simp [emb]⟩
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem real_grid (a b : ℝ) (ha : a^2 = 2) (hb : b^2 = 3)
    (A B C D : ℝ) :
    ∃ p q r s : ℤ, |emb p q r s a b - A| ≤ 12 ∧
                   |emb p q r s a (-b) - B| ≤ 12 ∧
                   |emb p q r s (-a) b - C| ≤ 12 ∧
                   |emb p q r s (-a) (-b) - D| ≤ 12 := by
  let P := (A+B+C+D)/4
  let Q := a*(A+B-C-D)/8
  let R := b*(A-B+C-D)/12
  let S := a*b*(A-B-C+D)/24
  refine ⟨⌊P⌋,⌊Q⌋,⌊R⌋,⌊S⌋,?_⟩
  have err (w : ℝ) : |(⌊w⌋ : ℝ) - w| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Int.floor_le w,Int.lt_floor_add_one w]
  have aux (x y z : ℝ) (hx : x^2 = 2) (hy : y^2 = 3)
      (hz : P + Q*x + R*y + S*x*y = z) : |emb ⌊P⌋ ⌊Q⌋ ⌊R⌋ ⌊S⌋ x y - z| ≤ 12 := by
    have bx : |x| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith
    have by' : |y| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith
    have ex := abs_le.mp (show |((⌊Q⌋ : ℝ)-Q)*x| ≤ 1*2 by
      rw [abs_mul]; exact mul_le_mul (err _) bx (abs_nonneg _) (by norm_num))
    have ey := abs_le.mp (show |((⌊R⌋ : ℝ)-R)*y| ≤ 1*2 by
      rw [abs_mul]; exact mul_le_mul (err _) by' (abs_nonneg _) (by norm_num))
    have ez := abs_le.mp (show |((⌊S⌋ : ℝ)-S)*x*y| ≤ 1*2*2 by
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (err _) bx (abs_nonneg _) (by norm_num))
        by' (abs_nonneg _) (by norm_num))
    unfold emb
    rw [abs_le]; constructor <;> linarith [abs_le.mp (err P)]
  have na : (-a)^2 = 2 := by simpa
  have nb : (-b)^2 = 3 := by simpa
  refine ⟨aux a b A ha hb ?_,aux a (-b) B ha nb ?_,
    aux (-a) b C na hb ?_,aux (-a) (-b) D na nb ?_⟩ <;>
    dsimp [P,Q,R,S] <;> ring_nf <;> simp only [ha,hb] <;> ring

private theorem choosePower (u v t : ℝ) (h : u*v = 1 ∨ u*v = -1)
    (hu : 1 < u) (hl : u ≤ 10) (ht : 1 ≤ t) :
    ∃ n : ℕ, 0 < |u^n| ∧ |u^n| ≤ t ∧ 0 < |v^n| ∧ |v^n| ≤ 10/t := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ht hu
  have k : |u^n| *|v^n| = 1 := by
    rw [← abs_mul,← mul_pow,abs_pow]
    rcases h with h|h <;> simp [h]
  have uu : |u^n| ≤ t := by rwa [abs_of_pos (pow_pos (by linarith : 0 < u) n)]
  have vv : 0 < |v^n| := by
    by_contra! hv
    have hz := le_antisymm hv (abs_nonneg _)
    rw [hz,mul_zero] at k; norm_num at k
  refine ⟨n,?_,uu,vv,?_⟩
  · rw [abs_of_pos (pow_pos (by linarith : 0 < u) n)]
    exact pow_pos (by linarith) _
  rw [le_div_iff₀ (by linarith : 0 < t)]
  rw [pow_succ] at hn'
  calc
    _ ≤ |v^n| *(|u^n| *u) := by
      rw [abs_of_pos (pow_pos (by linarith : 0 < u) n)]
      exact mul_le_mul_of_nonneg_left hn'.le vv.le
    _ = u := by rw [← mul_assoc,mul_comm |v^n|,k,one_mul]
    _ ≤ 10 := hl

theorem thin_cover (a b r : ℝ) (ha : a^2 = 2) (hb : b^2 = 3)
    (pa : 0 < a) (pb : 0 < b) (hr : 1 ≤ r) (A B C D : ℝ) :
    ∃ p q l s : ℤ, |emb p q l s a b - A| ≤ 12*r^11 ∧
      |emb p q l s a (-b) - B| ≤ 1200/r ∧
      |emb p q l s (-a) b - C| ≤ 1200/r ∧
      |emb p q l s (-a) (-b) - D| ≤ 1200/r^9 := by
  have rp : 0 < r := by linarith
  have hr5 : 1 ≤ r^5 := one_le_pow₀ hr
  have a2 : a < 2 := by nlinarith
  have b2 : b < 2 := by nlinarith
  have ab : (a*b)^2 = 6 := by rw [mul_pow, ha,hb]; norm_num
  obtain ⟨i,ia,ua,ib,va⟩ := choosePower (1+a) (1+ -a) (r^5)
    (Or.inr (by nlinarith)) (by linarith) (by linarith) hr5
  obtain ⟨j,ja,ub,jb,vb⟩ := choosePower (2+b) (2+ -b) (r^5)
    (Or.inl (by nlinarith)) (by linarith) (by linarith) hr5
  obtain ⟨k,ka,uc,kb,vc⟩ := choosePower (5+2*(a*b)) (5+2* -(a*b)) r
    (Or.inl (by nlinarith)) (by nlinarith) (by nlinarith) hr
  let U := fun x y : ℝ => (1+x)^i*(2+y)^j*(5+2*(x*y))^k
  have hi : Integral4 (fun x _ => 1+x) := ⟨1,1,0,0,by intros; simp [emb]⟩
  have hj : Integral4 (fun _ y => 2+y) := ⟨2,0,1,0,by intros; norm_num [emb]⟩
  have hk : Integral4 (fun x y => 5+2*(x*y)) :=
    ⟨5,0,0,2,by intros; norm_num [emb]; ring⟩
  have hu : Integral4 U := ((hi.pow i).mul (hj.pow j)).mul (hk.pow k)
  obtain ⟨p,q,l,s,hA,hB,hC,hD⟩ := real_grid a b ha hb (A/U a b)
    (B/U a (-b)) (C/U (-a) b) (D/U (-a) (-b))
  have he : Integral4 (emb p q l s) := ⟨p,q,l,s,by intros; rfl⟩
  obtain ⟨P,Q,L,S,H⟩ := hu.mul he
  have scale (x y z W : ℝ) (hx : x^2=2) (hy : y^2=3)
      (h : |emb p q l s x y - z/U x y| ≤ 12)
      (hn : 0 < |U x y|) (hw : 12*|U x y| ≤ W) :
      |emb P Q L S x y-z| ≤ W := by
    rw [← H x y hx hy]
    have hn' := abs_pos.mp hn
    dsimp only
    rw [show U x y * emb p q l s x y-z = (emb p q l s x y-z/U x y)*U x y by
        rw [sub_mul,div_mul_cancel₀ _ hn',mul_comm],abs_mul]
    exact (mul_le_mul_of_nonneg_right h hn.le).trans hw
  have na : (-a)^2=2 := by simpa
  have nb : (-b)^2=3 := by simpa
  simp only [mul_neg] at kb vc
  refine ⟨P,Q,L,S,scale a b A _ ha hb hA ?_ ?_,scale a (-b) B _ ha nb hB ?_ ?_,
    scale (-a) b C _ na hb hC ?_ ?_,scale (-a) (-b) D _ na nb hD ?_ ?_⟩ <;>
    simp only [U,abs_mul,neg_mul,mul_neg,neg_neg]
  · positivity
  · calc
      _ ≤ 12*(r^5*r^5*r) := by gcongr
      _ = _ := by ring
  · positivity
  · calc
      _ ≤ 12*(r^5*(10/r^5)*(10/r)) := by gcongr
      _ = _ := by field_simp; ring
  · positivity
  · calc
      _ ≤ 12*((10/r^5)*r^5*(10/r)) := by gcongr
      _ = _ := by field_simp; ring
  · positivity
  · calc
      _ ≤ 12*((10/r^5)*(10/r^5)*r) := by gcongr
      _ = _ := by field_simp; ring

/-- Explicit version of the slab lemma. The requested time window has scale
r^12. Each error component is O(1/r), its normal coordinate O(1/r^9). -/
theorem slab (a b r : ℝ) (ha : a^2 = 2) (hb : b^2 = 3)
    (pa : 0 < a) (pb : 0 < b) (hr : 1 ≤ r) (T u v w : ℝ) :
    ∃ t x y z : ℤ, |(t : ℝ)-T| ≤ 1200*r^11 ∧
      |(x : ℝ)-a*t+u| ≤ 4000/r ∧ |(y : ℝ)-b*t+v| ≤ 4000/r ∧
      |(z : ℝ)-a*b*t+w| ≤ 4000/r ∧
      |b*((x : ℝ)-a*t+u) + a*((y : ℝ)-b*t+v) - ((z : ℝ)-a*b*t+w)| ≤ 4000/r^9 := by
  have rp : 0 < r := by linarith
  let A := 4*T-a*u/2-b*v/3-a*b*w/6
  let B := -a*u/2+b*v/3+a*b*w/6
  let C := a*u/2-b*v/3+a*b*w/6
  let D := a*u/2+b*v/3-a*b*w/6
  obtain ⟨p,q,l,s,hA,hB,hC,hD⟩ := thin_cover a b r ha hb pa pb hr A B C D
  have hh : 1200/r^9 ≤ 1200/r := by
    apply div_le_div_of_nonneg_left (by norm_num) rp
    simpa using (pow_le_pow_right₀ hr (show 1 ≤ 9 by decide))
  have rr : 1200/r ≤ 1200*r^11 := by
    rw [div_le_iff₀ rp]; rw [mul_assoc,← pow_succ]
    change 1200 ≤ 1200 * r^12
    linarith [one_le_pow₀ hr (n := 12)]
  have ab : (a*b)^2 = 6 := by rw [mul_pow,ha,hb]; norm_num
  have ma : |a| ≤ 3 := by rw [abs_of_pos pa]; nlinarith
  have mb : |b| ≤ 3 := by rw [abs_of_pos pb]; nlinarith
  have mc : |a*b| ≤ 3 := by rw [abs_of_pos (mul_pos pa pb)]; nlinarith [sq_nonneg (a*b-3)]
  have bd {e f g : ℝ} (he : |e| ≤ 1200/r) (hf : |f| ≤ 1200/r)
      (hg : |g| ≤ 3) : |g*(e+f)/2| ≤ 4000/r := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hu := mul_le_mul hg ((abs_add_le _ _).trans (add_le_add he hf))
                    (abs_nonneg _) (by norm_num)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    refine hu.trans ?_
    field_simp
    norm_num
  refine ⟨p,2*q,3*l,6*s,?_,?_,?_,?_,?_⟩
  · have u1 := abs_le.mp hA
    have u2 := abs_le.mp (hB.trans rr)
    have u3 := abs_le.mp (hC.trans rr)
    have u4 := abs_le.mp (hD.trans (hh.trans rr))
    dsimp only [A,B,C,D,emb] at u1 u2 u3 u4
    rw [abs_le]
    constructor <;> linarith [show 0 < r^11 by positivity]
  · push_cast
    convert bd hC (hD.trans hh) ma using 1
    rw [show (2:ℝ)*q-a*p+u =
      -(a*((emb p q l s (-a) b-C)+(emb p q l s (-a) (-b)-D))/2) by
      dsimp only [C,D,emb]; ring_nf; simp only [ha]; ring,abs_neg]
  · push_cast
    convert bd hB (hD.trans hh) mb using 1
    rw [show (3:ℝ)*l-b*p+v =
      -(b*((emb p q l s a (-b)-B)+(emb p q l s (-a) (-b)-D))/2) by
      dsimp only [B,D,emb]; ring_nf; simp only [hb]; ring,abs_neg]
  · push_cast
    convert bd hB hC mc using 1
    rw [show (6:ℝ)*s-a*b*p+w =
      -(a*b*((emb p q l s a (-b)-B)+(emb p q l s (-a) b-C))/2) by
      dsimp only [B,C,emb]; ring_nf; simp only [ha,hb]; ring,abs_neg]
  · push_cast
    rw [show b*(2*q-a*p+u)+a*(3*l-b*p+v)-(6*s-a*b*p+w) =
        -(a*b*(emb p q l s (-a) (-b)-D)) by
          dsimp only [D,emb]; ring_nf; simp only [ha,hb]; ring,abs_neg,abs_mul]
    have hh' := mul_le_mul mc hD (abs_nonneg _) (by norm_num)
    refine hh'.trans ?_
    field_simp
    norm_num
