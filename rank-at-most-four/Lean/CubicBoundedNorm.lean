import CubicNormNormalization
import CubicCertificateLayout
import Lean.Util.CollectAxioms

namespace CubicIdealFrames
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicNormCompleteness
open CubicPrincipalStates CubicIdealHeights

abbrev coord (j : Fin 3) : Vec := Pi.single j 1

theorem columns_factor (A B : Mat) (sub : lattice A≤lattice B) : ∃ U : Mat,A=B*U := by
  have image (j : Fin 3) : A.mulVec (coord j)∈lattice B := sub ⟨coord j,rfl⟩
  choose u hu using image
  refine ⟨fun i j => u j i,?_⟩
  ext i j
  have hh : B.mulVec (u j)=A.mulVec (coord j) := hu j
  rw [show A.mulVec (coord j)=A.transpose j from Matrix.mulVec_single_one A j] at hh
  exact (congrFun hh i).symm

structure Frame (a b c : ℤ) (η : Vec) where
  basis : Mat
  forward : Mat
  back : Mat
  eqn : basis=mult a b c η*forward
  inverse : forward*back=1
  reverse : back*forward=1
  det : basis.det≠0

theorem frame_exists (a b c : ℤ) (η : Vec) (h : 0<(orderNorm a b c).val η) :
    ∃ F : Frame a b c η,SmallMat ((orderNorm a b c).val η) F.basis := by
  let M := mult a b c η
  let N := (orderNorm a b c).val η
  have eq : M.det=N := (orderNorm_val a b c η).symm
  have de : M.det≠0 := eq.trans_ne h.ne'
  have nb : (N.toNat:ℤ)=N := Int.toNat_of_nonneg h.le
  obtain ⟨U,size,tri,span⟩ := CubicSmallLatticeBases.small_basis (lattice M) N.toNat (by omega)
    (fun x => by rw [nb,←eq]; exact det_multiples M x)
  let H : Mat := fun i j => U j i
  have incl : lattice M ≤ lattice H := by
    rw [span]; apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨coord j,?_⟩
    change H.mulVec (coord j)=U j
    exact Matrix.mulVec_single_one H j
  have rev : lattice H≤lattice M := by
    rintro z ⟨w,hw⟩
    have row (j : Fin 3) : U j∈lattice M := span ▸ AddSubgroup.subset_closure ⟨j,rfl⟩
    change H.mulVec w=z at hw
    rw [←hw]
    have he : H.mulVec w=∑ j,w j • U j := by
      ext i; simp [H,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
    rw [he]; exact AddSubgroup.sum_mem _ fun j _ => (lattice M).zsmul_mem (row j) _
  obtain ⟨P,hP⟩ := columns_factor H M rev
  obtain ⟨Q,hQ⟩ := columns_factor M H incl
  have normal : M*(P*Q)=M*1 := by calc
    M*(P*Q)=H*Q := by rw [←mul_assoc,←hP]
    _=M*1 := by rw [←hQ,mul_one]
  have pq : P*Q=1 := by
    have hh := congrArg (fun X : Mat => M.adjugate*X) normal
    change M.adjugate*(M*(P*Q))=M.adjugate*(M*1) at hh
    rw [←mul_assoc M.adjugate M _,←mul_assoc M.adjugate M _,Matrix.adjugate_mul,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul] at hh
    ext i j
    have e := congrFun (congrFun hh i) j
    exact mul_left_cancel₀ de e
  have hd : H.det≠0 := by
    have := congrArg Matrix.det hQ
    rw [Matrix.det_mul] at this
    exact left_ne_zero_of_mul (this ▸ de)
  refine ⟨⟨H,P,Q,hP,pq,Matrix.mul_eq_one_comm.mp pq,hd⟩,?_⟩
  intro i j; change |U j i|≤N; rw [abs_of_nonneg (size j i).1,←nb]; exact (size j i).2

theorem seed_matrix (a b c : ℤ) : mult a b c seed=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mult,columns,seed,Matrix.one_apply]

def first (a b c : ℤ) : Frame a b c seed where
  basis := 1
  forward := 1
  back := 1
  eqn := by rw [seed_matrix,mul_one]
  inverse := one_mul _
  reverse := one_mul _
  det := by simp

end CubicIdealFrames
namespace CubicIntegralForms
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicNormCompleteness CubicDenseHeights
abbrev Quad := Fin 6 → ℤ
abbrev Cub := Fin 10 → ℤ
abbrev evQ (q : Quad) (x : Vec) := (form quadratics q).val x
abbrev evC (q : Cub) (x : Vec) := (form cubics q).val x
def dot (u x : Vec) := ∑ i,u i*x i

def timesLL (a b : Vec) : Quad :=
  ![a 0*b 0,a 0*b 1+a 1*b 0,a 0*b 2+a 2*b 0,a 1*b 1,a 1*b 2+a 2*b 1,a 2*b 2]
def timesQL (q : Quad) (u : Vec) : Cub :=
  ![q 0*u 0,q 0*u 1+q 1*u 0,q 0*u 2+q 2*u 0,q 1*u 1+q 3*u 0,
    q 1*u 2+q 2*u 1+q 4*u 0,q 2*u 2+q 5*u 0,q 3*u 1,
    q 3*u 2+q 4*u 1,q 4*u 2+q 5*u 1,q 5*u 2]
theorem ll_eval (a b x : Vec) : evQ (timesLL a b) x=dot a x*dot b x := by
  unfold evQ; rw [quadratic_eval]; simp [timesLL,dot,Fin.sum_univ_three]; ring
theorem ql_eval (q : Quad) (u x : Vec) : evC (timesQL q u) x=evQ q x*dot u x := by
  unfold evC evQ; rw [cubic_eval,quadratic_eval]; simp [timesQL,dot,Fin.sum_univ_three]; ring
theorem cadd (g h : Cub) (x : Vec) : evC (g+h) x=evC g x+evC h x := by simp only [evC,cubic_eval,Pi.add_apply]; ring
theorem csub (g h : Cub) (x : Vec) : evC (g-h) x=evC g x-evC h x := by simp only [evC,cubic_eval,Pi.sub_apply]; ring
theorem qsum (g : Fin 3 → Quad) (x : Vec) : evQ (∑ i,g i) x=∑ i,evQ (g i) x := by
  simp only [Fin.sum_univ_three,evQ,quadratic_eval,Pi.add_apply]; ring
theorem qscale (k : ℤ) (g : Quad) (x : Vec) : evQ (k • g) x=k*evQ g x := by simp only [evQ,quadratic_eval,Pi.smul_apply,smul_eq_mul]; ring

def entry (a b c : ℤ) (U : Mat) (i j : Fin 3) : Vec := fun k => mult a b c (fun l => U l k) i j
theorem entry_eval (a b c : ℤ) (U : Mat) (x : Vec) (i j : Fin 3) :
    dot (entry a b c U i j) x=mult a b c (U.mulVec x) i j := by
  fin_cases i <;> fin_cases j <;> simp [entry,dot,mult,columns,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

def denseNorm (a b c : ℤ) (U : Mat) : Cub :=
  let L := entry a b c U
  let t (i j k : Fin 3) := timesQL (timesLL (L 0 i) (L 1 j)) (L 2 k)
  t 0 1 2+t 1 2 0+t 2 0 1-t 2 1 0-t 1 0 2-t 0 2 1

theorem denseNorm_eval (a b c : ℤ) (U : Mat) (x : Vec) :
    evC (denseNorm a b c U) x=(orderNorm a b c).val (U.mulVec x) := by
  rw [orderNorm_val,Matrix.det_fin_three]
  simp only [denseNorm,cadd,csub,ql_eval,ll_eval,entry_eval,mult]
  ring

def denseSquare (a b c : ℤ) (U V : Mat) (i : Fin 3) : Quad :=
  ∑ j,V i j • ∑ k,timesLL (entry a b c U j k) (U k)

theorem denseSquare_eval (a b c : ℤ) (U V : Mat) (x : Vec) :
    (fun i => evQ (denseSquare a b c U V i) x)=V.mulVec ((mult a b c (U.mulVec x)).mulVec (U.mulVec x)) := by
  ext i; simp only [denseSquare,qsum,qscale,ll_eval,entry_eval]; rfl
end CubicIntegralForms
namespace CubicFrameTransitions
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicNormCompleteness CubicPrincipalStates
open CubicIdealHeights CubicTransportBits CubicIdealFrames CubicIntegralForms CubicNormNormalization
variable {a b c : ℤ}
abbrev pr (a b c : ℤ) (x y : Vec) := (mult a b c x).mulVec y
theorem pr_assoc (x y z : Vec) : pr a b c (pr a b c x y) z=pr a b c x (pr a b c y z) := by
  simp only [pr,mult_mul,Matrix.mulVec_mulVec]

theorem regroup (p x z : Vec) : pr a b c p (pr a b c (pr a b c x z) (pr a b c x z))=
    pr a b c (pr a b c p (pr a b c x x)) (pr a b c z z) := by
  letI : Std.Associative (pr a b c) := ⟨pr_assoc⟩
  letI : Std.Commutative (pr a b c) := ⟨product_comm a b c⟩
  ac_rfl

theorem smul_pr (d : ℤ) (x z : Vec) : pr a b c (d • x) z=d • pr a b c x z := by
  unfold pr; rw [product_comm a b c (d • x) z,Matrix.mulVec_smul,product_comm a b c z x]

variable {x y : Vec}
def Fform (F : Frame a b c x) := denseNorm a b c F.forward
def move (F : Frame a b c x) (G : Frame a b c y) : DenseStep :=
  ⟨Fform G,denseSquare a b c F.forward G.back⟩
def position (F : Frame a b c x) : Vec := F.back.mulVec seed
abbrev vectorQ (st : DenseStep) (w : Vec) : Vec := fun j => evQ (st.quadratic j) w

theorem f_normal (F : Frame a b c x) (w : Vec) :
    (orderNorm a b c).val x*evC (Fform F) w=(orderNorm a b c).val (F.basis.mulVec w) := by
  rw [F.eqn,←Matrix.mulVec_mulVec,norm_mul]; exact congrArg _ (denseNorm_eval ..)

theorem move_image (F : Frame a b c x) (G : Frame a b c y) (w : Vec) :
    G.forward.mulVec (vectorQ (move F G) w)=pr a b c (F.forward.mulVec w) (F.forward.mulVec w) := by
  rw [show vectorQ (move F G) w=G.back.mulVec (pr a b c (F.forward.mulVec w) (F.forward.mulVec w)) from denseSquare_eval ..,
    Matrix.mulVec_mulVec,G.inverse,Matrix.one_mulVec]

theorem moves_norm (F : Frame a b c x) (G : Frame a b c y) (w : Vec) :
    evC (move F G).cubic (vectorQ (move F G) w)=(evC (Fform F) w)^2 := by
  change evC (denseNorm _ _ _ _) _=evC (denseNorm _ _ _ _) _^2
  rw [denseNorm_eval,denseNorm_eval,move_image,norm_mul,pow_two]

theorem moves_point (F : Frame a b c x) (G : Frame a b c y) :
    vectorQ (move F G) (position F)=position G := by
  rw [show vectorQ (move F G) (position F)=_ from denseSquare_eval ..]
  change G.back.mulVec (pr a b c (F.forward.mulVec (F.back.mulVec seed)) (F.forward.mulVec (F.back.mulVec seed)))=G.back.mulVec seed
  rw [Matrix.mulVec_mulVec seed F.forward F.back,F.inverse,Matrix.one_mulVec]; unfold pr; rw [at_seed]

theorem at_position (F : Frame a b c x) : F.basis.mulVec (position F)=x := by
  rw [F.eqn,←Matrix.mulVec_mulVec,position,Matrix.mulVec_mulVec seed F.forward F.back,F.inverse,Matrix.one_mulVec,at_seed]

theorem transport_id (F : Frame a b c x) (G : Frame a b c y) (p : Vec) (d : ℤ)
    (eq : pr a b c p (pr a b c x x)=d • y) (w : Vec) :
    d • G.basis.mulVec (vectorQ (move F G) w)=pr a b c p (pr a b c (F.basis.mulVec w) (F.basis.mulVec w)) := by
  rw [G.eqn,←Matrix.mulVec_mulVec,move_image,F.eqn,←Matrix.mulVec_mulVec]
  change d • pr a b c y (pr a b c _ _)=pr a b c p (pr a b c (pr a b c x _) (pr a b c x _))
  rw [regroup,eq,smul_pr]

theorem cubic_bits (F : Frame a b c x) (S : ℕ) (H : ℤ) (lo : 1≤H) (hi : H≤2^S)
    (nx : 0<(orderNorm a b c).val x) (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (hf : SmallMat H F.basis) :
    ∀ j,|Fform F j|≤(2:ℤ)^(24+21*(S+1)) := by
  let jnk : Fin 3 → Quad := fun _ _ => 0
  have zv (w : Vec) : (fun j => evQ (jnk j) w)=(0:Vec) := by ext j; simp [evQ,jnk,CubicDenseHeights.quadratic_eval]
  have small : Small H (0:Vec) := by intro j; simp; omega
  have mm : mult a b c (0:Vec)=0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [mult,columns]
  apply (encoded_transport S lo hi nx (by decide : (1:ℤ)≤1) ha hb hc F.basis F.basis hf hf F.det (0:Vec) small
    (Fform F) jnk (f_normal F) (fun w => by rw [zv,mm]; simp)).1

end CubicFrameTransitions
namespace CubicBalancedGenerators
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicNormCompleteness CubicPrincipalStates
open CubicIdealHeights CubicOrderBalance CubicOrderUnitBound CubicNormNormalization CubicBalancedHeights
def steps (S : ℕ) := 36*(3*S+8)
def width (S : ℕ) := 3*(S+5)
def cap (S : ℕ) := 2^(width S)

theorem enlarge {B K t s w : ℝ} (b : 1≤B) (k : B≤K) (ht : 0<t) (h : Balanced B t s w) :
    Balanced K t s w := by
  have bp : 0<B := zero_lt_one.trans_le b
  have kp := bp.trans_le k
  have sq := pow_le_pow_left₀ bp.le k 2
  exact ⟨(div_le_div_of_nonneg_left ht.le (sq_pos_of_pos bp) sq).trans h.1,
    h.2.1.trans (mul_le_mul_of_nonneg_right k ht.le),
    (one_div_le_one_div_of_le (mul_pos bp ht) (mul_le_mul_of_nonneg_right k ht.le)).trans h.2.2.1,
    h.2.2.2.trans (div_le_div_of_nonneg_right sq ht.le)⟩

theorem scale_caps (S : ℕ) : 4≤cap S ∧ 2^S≤cap S ∧ (2*(4*(2^S+1)))^3≤cap S := by
  have w : 2*(4*(2^S+1))≤2^(S+4) := by rw [pow_add]; have := Nat.one_le_two_pow (n:=S); norm_num; omega
  have q : 2^2≤cap S := Nat.pow_le_pow_right (by decide) (by unfold width; omega)
  refine ⟨q,Nat.pow_le_pow_right (by decide) (by unfold width; omega),?_⟩
  calc
    _≤(2^(S+4))^3 := Nat.pow_le_pow_left w 3
    _=2^((S+4)*3) := (pow_mul ..).symm
    _≤_ := Nat.pow_le_pow_right (by decide) (by unfold width; omega)

theorem sq_coord {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (z : Vec) :
    CubicMinkowskiBalance.imagSq (CubicMinkowskiBalance.coords (powerBasis θ u v σ.pos) z)=complexSquare u v z := by
  rw [coordinate]; simp [CubicMinkowskiBalance.imagSq,complexSquare,CubicNormNormalization.realPart,imagPart]

theorem generators {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off y : Vec) (det : A.det≠0) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S) (hA : ∀ i j,|A i j|≤(2:ℤ)^S)
    (np : 0<(orderNorm a b c).val (off+A.mulVec y)) (nh : (orderNorm a b c).val (off+A.mulVec y)≤(2:ℤ)^S) :
    ∃ (η : ℕ → Vec) (t : ℕ → ℝ),η 0=seed ∧ (∃ y',η (steps S)=off+A.mulVec y') ∧
      (orderNorm a b c).val (η (steps S))=(orderNorm a b c).val (off+A.mulVec y) ∧
      (∀ i,0<t i ∧ t (i+1)=(t i)^2) ∧
      ∀ i, 0<(orderNorm a b c).val (η i) ∧ (orderNorm a b c).val (η i)≤cap S ∧
        Balanced (cap S) (t i) (realValue θ (η i)) (complexSquare u v (η i)) := by
  obtain ⟨y',eq,t,last,tlo,thi,alllo,square⟩ := input_schedule σ A off y det S ha hb hc hA np
  let z := off+A.mulVec y'
  let H := 2^S
  let B := 4*(H+1)
  let W := 2*B
  let K := cap S
  have hb' : (1:ℝ)≤B := by dsimp [B]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) H]
  have hw : 1≤W := by exact Nat.mul_pos (by decide : 0<2) (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos H))
  obtain ⟨four,hh,cube⟩ := scale_caps S
  change W^3≤K at cube
  have wle : W≤K := (show W≤W^3 by nlinarith only [Nat.mul_le_mul (show 1≤W*W by nlinarith only [Nat.mul_le_mul hw hw]) (le_refl W)]).trans cube
  have k4 : (4:ℝ)≤K := by exact_mod_cast four
  have k1 : (1:ℝ)≤K := by linarith
  have kk : (1:ℝ)≤(K:ℝ)^2 := one_le_pow₀ k1
  have hp (i) : 0<t i := zero_lt_one.trans_le (alllo i)
  have cov := covolume_bound σ H (by dsimp [H]; exact_mod_cast ha) (by dsimp [H]; exact_mod_cast hb) (by dsimp [H]; exact_mod_cast hc)
  choose mid _ bal nlo nhi using fun i => scale_element σ B (t i) hb' (hp i) cov
  let η (i : ℕ) := if i=0 then seed else if i=steps S then z else mid i
  have ns : steps S≠0 := by unfold steps; omega
  have start : η 0=seed := by simp [η]
  have stop : η (steps S)=z := by simp [η,ns]
  refine ⟨η,t,start,⟨y',stop⟩,stop ▸ eq,fun i => ⟨hp i,square i⟩,?_⟩
  intro i
  by_cases h0 : i=0
  · subst i; rw [start,norm_seed]; refine ⟨by decide,by exact_mod_cast (show 1≤K by omega),?_⟩
    have max3 : t 0≤3 := thi.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have k0 := alllo 0
    have ip := hp 0
    have kp : 0<(K:ℝ)^2 := by positivity
    have wx : complexSquare u v seed=1 := by simp [complexSquare,CubicNormNormalization.realPart,imagPart,seed]
    have sx : realValue θ seed=1 := by simp [realValue,seed]
    rw [sx,wx]
    refine ⟨(div_le_iff₀ kp).mpr ?_,?_,(div_le_iff₀ (mul_pos (by linarith) ip)).mpr ?_,(le_div_iff₀ ip).mpr ?_⟩
    all_goals nlinarith only [max3,k0,k4,one_le_mul_of_one_le_of_one_le k1 k0,one_le_pow₀ (a:=(K:ℝ)/4) (by linarith) (n:=2)]
  · by_cases he : i=steps S
    · subst i; rw [stop]
      have ep : 0<(orderNorm a b c).val z := eq ▸ np
      have eb : (orderNorm a b c).val z≤K := eq ▸ nh.trans (by exact_mod_cast hh)
      refine ⟨ep,eb,?_⟩
      have nn := norm_formula σ z
      rw [sq_coord σ z] at nn
      change t (steps S)=realValue θ z at last
      rw [←last] at nn ⊢
      have hn : (1:ℝ)≤(orderNorm a b c).val z := by exact_mod_cast (show 1≤(orderNorm a b c).val z from ep)
      have hu : ((orderNorm a b c).val z:ℝ)≤K := by exact_mod_cast eb
      have ip := hp (steps S)
      have kp : (0:ℝ)<K := by linarith
      refine ⟨(div_le_iff₀ (sq_pos_of_pos kp)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left kk ip.le]),
        by nlinarith only [mul_le_mul_of_nonneg_right k1 ip.le],
        (div_le_iff₀ (mul_pos kp ip)).mpr ?_,(le_div_iff₀ ip).mpr ?_⟩
      · nlinarith only [nn,hn,mul_le_mul_of_nonneg_right k1 (zero_le_one.trans hn),congrArg (fun h : ℝ => (K:ℝ)*h) nn]
      · nlinarith only [nn,hu,mul_nonneg kp.le (sub_nonneg.mpr k1)]
    · simp only [η,if_neg h0,if_neg he]
      have hi : (orderNorm a b c).val (mid i)≤(W^3:ℕ) := by exact_mod_cast nhi i
      refine ⟨nlo i,hi.trans (by exact_mod_cast cube),?_⟩
      have hh' := bal i
      rw [sq_coord σ (mid i)] at hh'
      apply enlarge (B:=(W:ℝ)) (by exact_mod_cast hw) (by exact_mod_cast wle) (hp i)
      simpa only [W,Nat.cast_mul,Nat.cast_ofNat] using hh'
end CubicBalancedGenerators
namespace CubicShortChain
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicCertificateChain CubicNormCompleteness
open CubicIdealFrames CubicFrameTransitions CubicIntegralForms CubicIdealHeights CubicDenseEncoding
variable {a b c : ℤ} {η : ℕ → Vec}
abbrev Bundle (a b c : ℤ) (η : ℕ → Vec) := (i : ℕ) → Frame a b c (η i)
def decodeStep (s : DenseStep) : Step := ⟨form cubics s.cubic,fun i => form quadratics (s.quadratic i)⟩
def chain (F : Bundle a b c η) (i : ℕ) : ℕ → List DenseStep
  | 0 => []
  | k+1 => move (F i) (F (i+1))::chain F (i+1) k

theorem length (F : Bundle a b c η) (i k : ℕ) : (chain F i k).length=k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [chain,ih]

theorem chain_data (F : Bundle a b c η) (i k : ℕ) (p : Expr) (init : ∀ z,p.val z=evC (Fform (F i)) z) :
    let ss := (chain F i k).map decodeStep
    compatible p ss ∧ (∀ z,(lastForm p ss).val z=evC (Fform (F (i+k))) z) ∧
      expandPoint (position (F i)) ss=position (F (i+k)) := by
  induction k generalizing i p with
  | zero => exact ⟨trivial,init,rfl⟩
  | succ k ih =>
    let st := move (F i) (F (i+1))
    obtain ⟨ok,last,point⟩ := ih (i+1) (decodeStep st).form (fun _ => rfl)
    have e : i+1+k=i+(k+1) := by omega
    rw [e] at last point
    change ((∀ z,(decodeStep st).form.val (applyMap (decodeStep st).quad z)=(p.val z)^2) ∧ _) ∧ _ ∧ _
    refine ⟨⟨fun z => (moves_norm (F i) (F (i+1)) z).trans (congrArg (·^2) (init z).symm),ok⟩,last,?_⟩
    change expandPoint (vectorQ st (position (F i))) _=_
    rw [show vectorQ st (position (F i))=position (F (i+1)) from moves_point ..]; exact point

theorem mem_chain {F : Bundle a b c η} {i k : ℕ} {s : DenseStep} (hs : s∈chain F i k) :
    ∃ j,s=move (F j) (F (j+1)) := by
  induction k generalizing i with
  | zero => simp [chain] at hs
  | succ k ih =>
    rcases List.mem_cons.mp hs with e|h
    · exact ⟨_,e⟩
    · exact ih h

theorem reduce_small (m : ℤ) (hm : m≠0) (z : Vec) : Small |m| (reduce m z) := by
  intro i; change |z i%m|≤|m|; rw [abs_of_nonneg (Int.emod_nonneg _ hm),←Int.natCast_natAbs]
  exact (Int.emod_lt _ hm).le

theorem residue_small (m : ℤ) (hm : m≠0) (ss : List Step) (r : Vec) (hr : Small |m| r) :
    Small |m| (residues m r ss) := by
  induction ss generalizing r with
  | nil => exact hr
  | cons s ss ih => exact ih _ (reduce_small m hm _)

theorem build_certificate (F : Bundle a b c η) (n : ℕ) (A : Mat) (off y : Vec) (T : ℤ)
    (det : A.det≠0) (at0 : (F 0).forward=1) (p0 : position (F 0)=seed) (stop : η n=off+A.mulVec y)
    (pos : 0<(orderNorm a b c).val (η n)) (cap : (orderNorm a b c).val (η n)≤T) :
    ∃ (d : Dense) (r : Vec), d.steps=chain F 0 n ∧ d.output=(F n).basis ∧ d.value=(orderNorm a b c).val (η n) ∧
      Small |A.det| r ∧ d.output.mulVec r=off+A.mulVec d.residueLift ∧ test a b c A off T d=true := by
  let N := orderNorm a b c
  let B : Map3 := fun i => form linears ((F n).basis i)
  let ds := chain F 0 n
  let ss := ds.map decodeStep
  have init (z : Vec) : N.val z=evC (Fform (F 0)) z := by rw [Fform,denseNorm_eval,at0,Matrix.one_mulVec]
  obtain ⟨ok,last,point⟩ := chain_data F 0 n N init
  rw [Nat.zero_add] at last point
  rw [p0] at point
  have terminal (w : Vec) : N.val (applyMap B w)=N.val (η n)*(lastForm N ss).val w := by
    rw [read_matrix (F n).basis w,last]; exact (f_normal (F n) w).symm
  have reach : ∃ u,applyMap B (expandPoint seed ss)=off+A.mulVec u := by
    refine ⟨y,?_⟩; rw [read_matrix (F n).basis,point,at_position,stop]
  obtain ⟨lift,pass⟩ := (accepts_iff_in_coset N A off T _ ss B (norm_seed ..) ok pos cap terminal).mpr reach
  let r := residues A.det (reduce A.det seed) ss
  let d : Dense := ⟨ds,(F n).basis,N.val (η n),lift⟩
  have hgood : test a b c A off T d=true := pass
  have walk' := checks_all_identities A.det (reduce A.det seed) ok
  change walk A.det N (reduce A.det seed) ss=some (lastForm N ss,r) at walk'
  change (match walk A.det N (reduce A.det seed) ss with
    | none => false
    | some (g,v) => decide (N.val seed=1 ∧ 0<N.val (η n) ∧ N.val (η n)≤T ∧
      (N.sub B).equal (.mul (.c (N.val (η n))) g)=true ∧ applyMap B v=off+A.mulVec lift))=true at pass
  rw [walk'] at pass
  have hlast := (of_decide_eq_true pass).2.2.2.2
  refine ⟨d,r,rfl,rfl,rfl,residue_small _ det _ _ (reduce_small _ det _),?_,hgood⟩
  exact (read_matrix (F n).basis r).symm.trans hlast

end CubicShortChain
namespace CubicShortCertificates
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicNormCompleteness CubicPrincipalStates
open CubicIdealHeights CubicOrderBalance CubicNormNormalization CubicBalancedHeights CubicBalancedGenerators
open CubicIdealFrames CubicIntegralForms CubicFrameTransitions CubicShortChain CubicDenseEncoding CubicTransportBits
def transportWidth (S : ℕ) := 25+21*width S
def fieldWidth (S : ℕ) := 24+21*(transportWidth S+1)
def payload (S : ℕ) := bitCount (steps S) (fieldWidth S)

theorem payload_formula (S : ℕ) : payload S=(3024*S+8077)*(1323*S+7187) := by
  unfold payload bitCount steps fieldWidth transportWidth width
  ring

def initial {a b c : ℤ} {z : Vec} (h : z=seed) : Frame a b c z := h ▸ first a b c
theorem init_props {a b c : ℤ} {z : Vec} (h : z=seed) :
    (initial (a:=a) (b:=b) (c:=c) h).basis=1 ∧ (initial (a:=a) (b:=b) (c:=c) h).forward=1 ∧
    position (initial (a:=a) (b:=b) (c:=c) h)=seed := by subst z; exact ⟨rfl,rfl,Matrix.one_mulVec _⟩

theorem frames {a b c : ℤ} {η : ℕ → Vec} (K : ℕ) (hK : 1≤K) (hs : η 0=seed)
    (h : ∀ i,0<(orderNorm a b c).val (η i) ∧ (orderNorm a b c).val (η i)≤K) :
    ∃ F : Bundle a b c η,(F 0).forward=1 ∧ position (F 0)=seed ∧ ∀ i,SmallMat K (F i).basis := by
  choose G small using fun i => frame_exists _ _ _ _ (h i).1
  let F (i : ℕ) : Frame a b c (η i) := if hi : i=0 then initial (hi ▸ hs) else G i
  have e : F 0=initial hs := dif_pos rfl
  refine ⟨F,e ▸ (init_props hs).2.1,e ▸ (init_props hs).2.2,?_⟩
  intro i k l; by_cases hi : i=0
  · subst i; rw [e,(init_props hs).1]; simp [Matrix.one_apply]; split <;> simp_all
  · rw [show F i=G i from dif_neg hi]; exact (small i k l).trans (h i).2

set_option maxHeartbeats 1200000 in
theorem lift_bits (S : ℕ) (A H : Mat) (off r z : Vec) (det : A.det≠0)
    (hA : SmallMat ((2:ℤ)^S) A) (hH : SmallMat (cap S) H) (ho : Small ((2:ℤ)^S) off)
    (hr : Small |A.det| r) (eq : H.mulVec r=off+A.mulVec z) : Small ((2:ℤ)^fieldWidth S) z := by
  let K : ℤ := cap S
  have kpos : 1≤K := by dsimp only [K]; exact_mod_cast (show 1≤cap S by have := (scale_caps S).1; omega)
  have hk : (2:ℤ)^S≤K := by dsimp only [K]; exact_mod_cast (scale_caps S).2.1
  have kd : |A.det|≤K := by
    have base := CubicTranslationHeight.det_bound A (by positivity : (0:ℤ)≤2^S) hA
    have large : (2:ℤ)^(3*S+3)=((2:ℤ)^S)^3*8 := by rw [Nat.mul_comm 3 S,pow_add,pow_mul]; norm_num
    calc
      _≤(2:ℤ)^(3*S+3) := by rw [large]; nlinarith only [base,pow_nonneg (by positivity : (0:ℤ)≤2^S) 3]
      _≤(2:ℤ)^(width S) := pow_le_pow_right₀ (by norm_num) (by unfold width; omega)
      _=K := by simp [K,cap]
  have ll := lift_bound A H off r z K K (zero_le_one.trans kpos) (zero_le_one.trans kpos)
    (fun i j => (hA i j).trans hk) hH (fun i => (ho i).trans hk) (fun i => (hr i).trans kd) det eq
  have mx : max K (3*K*K+K)≤4*K^2 := by
    apply max_le <;> nlinarith only [mul_nonneg (by omega : 0≤K) (sub_nonneg.mpr kpos),sq_nonneg K]
  have pp : 6*(max K (3*K*K+K))^3≤(2:ℤ)^(9+6*width S) := by
    have hi := pow_le_pow_left₀ (show 0 ≤ max K (3*K*K+K) from (by omega : 0≤K).trans (le_max_left ..)) mx 3
    rw [pow_add,Nat.mul_comm 6,pow_mul,show (2:ℤ)^width S=K by simp [K,cap]]
    norm_num; nlinarith only [hi,pow_nonneg (by omega : 0≤K) 6]
  intro i; exact (ll i).trans (pp.trans (pow_le_pow_right₀ (by decide) (by unfold fieldWidth transportWidth; omega)))

theorem short {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off y : Vec) (det : A.det≠0) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (hA : SmallMat ((2:ℤ)^S) A) (ho : Small ((2:ℤ)^S) off)
    (T : ℤ) (np : 0<(orderNorm a b c).val (off+A.mulVec y)) (nh : (orderNorm a b c).val (off+A.mulVec y)≤T) (ht : T≤(2:ℤ)^S) :
    ∃ d : Dense,d.steps.length=steps S ∧ Fits (fieldWidth S) d ∧
      d.value=(orderNorm a b c).val (off+A.mulVec y) ∧ test a b c A off T d=true := by
  obtain ⟨η,t,first',⟨y',stop⟩,last,ta,hη⟩ := generators σ A off y det S ha hb hc hA np (nh.trans ht)
  let K := cap S
  let R := transportWidth S
  let P : ℤ := 2^R
  have k1 : 1≤K := by have := (scale_caps S).1; omega
  have kS : (2:ℤ)^S≤(K:ℤ) := by exact_mod_cast (scale_caps S).2.1
  have kp : (K:ℤ)≤P := by
    change ((2^(width S):ℕ):ℤ)≤2^(transportWidth S); push_cast
    exact pow_le_pow_right₀ (by norm_num) (by unfold transportWidth; omega)
  have p1 : 1≤P := one_le_pow₀ (by decide : (1:ℤ)≤2)
  obtain ⟨F,f0,p0,hs⟩ := frames K k1 first' (fun i => ⟨(hη i).1,(hη i).2.1⟩)
  obtain ⟨d,r,ds,matrix,value,smallR,eq,accept⟩ := build_certificate F (steps S) A off y' T det f0 p0 stop (hη _).1 (last ▸ nh)
  have sts (j) : (∀ i,|(move (F j) (F (j+1))).cubic i|≤(2:ℤ)^fieldWidth S) ∧
      ∀ i k,|(move (F j) (F (j+1))).quadratic i k|≤(2:ℤ)^fieldWidth S := by
    obtain ⟨p,hp,smallP,_⟩ := numerator_bits σ (η j) (η (j+1)) (t j) (width S) K k1 le_rfl
      (ha.trans kS) (hb.trans kS) (hc.trans kS) (hη j).1 (hη j).2.1 (ta j).1 (hη j).2.2 ((ta j).2 ▸ (hη (j+1)).2.2)
    have fg (i) := fun k l => (hs i k l).trans kp
    have apos := ha.trans (kS.trans kp)
    have bpos := hb.trans (kS.trans kp)
    have cpos := hc.trans (kS.trans kp)
    exact ⟨cubic_bits (F (j+1)) R P p1 le_rfl (hη _).1 apos bpos cpos (fg _),
      (encoded_transport R p1 le_rfl (hη j).1 (one_le_pow₀ (hη j).1) apos bpos cpos _ _ (fg j) (fg (j+1)) (F (j+1)).det p smallP
        (Fform (F j)) (move (F j) (F (j+1))).quadratic (f_normal (F j)) (transport_id (F j) (F (j+1)) p _ hp)).2⟩
  have kw : (K:ℤ)≤(2:ℤ)^fieldWidth S := kp.trans (pow_le_pow_right₀ (by decide) (by unfold fieldWidth R; omega))
  have member (i : Fin d.steps.length) := List.get_mem d.steps i
  have each (i : Fin d.steps.length) : ∃ j,d.steps.get i=move (F j) (F (j+1)) := mem_chain (by rw [←ds]; exact member i : d.steps.get i∈chain F 0 (steps S))
  refine ⟨d,ds ▸ length F 0 _,?_,value.trans last,accept⟩
  refine ⟨?_,?_,matrix ▸ (fun i j => (hs _ i j).trans kw),?_,lift_bits S A d.output off r d.residueLift det hA (matrix ▸ hs _) ho smallR eq⟩
  · intro i; obtain ⟨j,hj⟩ := each i; rw [hj]; exact (sts j).1
  · intro i; obtain ⟨j,hj⟩ := each i; rw [hj]; exact (sts j).2
  · rw [value,abs_of_nonneg (hη _).1.le]; exact (hη _).2.1.trans kw

local instance (w : ℕ) : Fintype (WInt w) := inferInstanceAs (Fintype (Fin (2^(w+2))))
local instance (w : ℕ) : DecidableEq (WInt w) := inferInstanceAs (DecidableEq (Fin (2^(w+2))))

def boundedTest (a b c : ℤ) (A : Mat) (off : Vec) (T : ℤ) (S : ℕ) : Bool :=
  decide (∃ f : CubicCertificateLayout.Fields (steps S) (fieldWidth S),
    test a b c A off T (read ((CubicCertificateLayout.fieldsEquiv _ _).symm f))=true)

theorem exact {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off : Vec) (det : A.det≠0) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (hA : SmallMat ((2:ℤ)^S) A) (ho : Small ((2:ℤ)^S) off) (T : ℤ) (ht : T≤(2:ℤ)^S) :
    boundedTest a b c A off T S=true ↔ ∃ y : Vec,
      0<(orderNorm a b c).val (off+A.mulVec y) ∧ (orderNorm a b c).val (off+A.mulVec y)≤T := by
  unfold boundedTest
  constructor
  · intro h; obtain ⟨f,ok⟩ := of_decide_eq_true h; exact verify_sound ok
  · rintro ⟨y,hp,hh⟩
    obtain ⟨d,len,fit,_,ok⟩ := short σ A off y det S ha hb hc hA ho T hp hh ht
    have pack : ∃ p : Packed (steps S) (fieldWidth S),test a b c A off T (read p)=true := by
      rw [←len]; exact ⟨write _ d fit,(packed_acceptance _ _ _ _ _ _ _ _ fit).trans ok⟩
    obtain ⟨p,pp⟩ := pack
    exact decide_eq_true ⟨CubicCertificateLayout.fieldsEquiv _ _ p,by simpa using pp⟩

end CubicShortCertificates
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let claims : List Name := [`CubicIdealFrames.columns_factor,
    `CubicIdealFrames.frame_exists,
    `CubicIdealFrames.seed_matrix,
    `CubicIntegralForms.ll_eval,
    `CubicIntegralForms.ql_eval,
    `CubicIntegralForms.cadd,
    `CubicIntegralForms.csub,
    `CubicIntegralForms.qsum,
    `CubicIntegralForms.qscale,
    `CubicIntegralForms.entry_eval,
    `CubicIntegralForms.denseNorm_eval,
    `CubicIntegralForms.denseSquare_eval,
    `CubicFrameTransitions.pr_assoc,
    `CubicFrameTransitions.regroup,
    `CubicFrameTransitions.smul_pr,
    `CubicFrameTransitions.f_normal,
    `CubicFrameTransitions.move_image,
    `CubicFrameTransitions.moves_norm,
    `CubicFrameTransitions.moves_point,
    `CubicFrameTransitions.at_position,
    `CubicFrameTransitions.transport_id,
    `CubicFrameTransitions.cubic_bits,
    `CubicBalancedGenerators.enlarge,
    `CubicBalancedGenerators.scale_caps,
    `CubicBalancedGenerators.sq_coord,
    `CubicBalancedGenerators.generators,
    `CubicShortChain.length,
    `CubicShortChain.chain_data,
    `CubicShortChain.mem_chain,
    `CubicShortChain.reduce_small,
    `CubicShortChain.residue_small,
    `CubicShortChain.build_certificate,
    `CubicShortCertificates.payload_formula,
    `CubicShortCertificates.init_props,
    `CubicShortCertificates.frames,
    `CubicShortCertificates.lift_bits,
    `CubicShortCertificates.short,
    `CubicShortCertificates.exact]
  for k in claims do
    unless env.contains k do throwError "missing declaration {k}"
  let (_, result) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
