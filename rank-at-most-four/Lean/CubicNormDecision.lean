import CubicBoundedNorm
namespace CubicFiniteHorizon
variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A]
def nextSet (edge : X → A → Option X) (targets : Finset X) : Finset X :=
  Finset.univ.filter fun x => decide (∃ a,∃ y∈targets,edge x a=some y)
def table (edge : X → A → Option X) (finish : X → Bool) : ℕ → Finset X
  | 0 => Finset.univ.filter (fun x => finish x=true)
  | k+1 => nextSet edge (table edge finish k)
def run (edge : X → A → Option X) (x : X) : List A → Option X
  | [] => some x
  | a::as => (edge x a).bind (fun y => run edge y as)
theorem table_exact (edge : X → A → Option X) (finish : X → Bool) (k : ℕ) (x : X) :
    x∈table edge finish k ↔ ∃ acts : List A,acts.length=k ∧ ∃ y,run edge x acts=some y ∧ finish y=true := by
  induction k generalizing x with
  | zero => simp [table,run]
  | succ k ih =>
    simp only [table,nextSet,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
    constructor
    · rintro ⟨a,y,hy,step⟩
      obtain ⟨as,len,z,hz,hf⟩ := (ih y).mp hy
      exact ⟨a::as,by simp [len],z,by simpa [run,step] using hz,hf⟩
    · rintro ⟨as,len,z,hz,hf⟩
      cases as with
      | nil => simp at len
      | cons a as =>
        cases he : edge x a with
        | none => simp [run,he] at hz
        | some y =>
          exact ⟨a,y,(ih y).mpr ⟨as,by simpa using len,z,by simpa [run,he] using hz,hf⟩,he⟩
end CubicFiniteHorizon
namespace CubicNormStateSearch
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicCertificateChain CubicNormCompleteness
open CubicDenseEncoding CubicCertificateLayout CubicShortCertificates CubicShortChain CubicFiniteHorizon CubicBalancedGenerators
local instance (w : ℕ) : Fintype (WInt w) := inferInstanceAs (Fintype (Fin (2^(w+2))))
local instance (w : ℕ) : DecidableEq (WInt w) := inferInstanceAs (DecidableEq (Fin (2^(w+2))))
abbrev Act (w : ℕ) := (Fin 10 → WInt w) × (Fin 3 → Fin 6 → WInt w)
abbrev EndCode (w : ℕ) := (Fin 3 → Fin 3 → WInt w) × WInt w × (Fin 3 → WInt w)
abbrev Node (m : ℤ) (w : ℕ) := Option ((Fin 10 → WInt w) × (Fin 3 → Fin (m.natAbs+1)))
def dense {w : ℕ} (a : Act w) : DenseStep := ⟨fun i => decode w (a.1 i),fun i j => decode w (a.2 i j)⟩
def out {w : ℕ} (e : EndCode w) : Mat := fun i j => decode w (e.1 i j)
def val {w : ℕ} (e : EndCode w) := decode w e.2.1
def lift {w : ℕ} (e : EndCode w) : Vec := fun i => decode w (e.2.2 i)
def encR (m : ℤ) (hm : m≠0) (z : Vec) (i : Fin 3) : Fin (m.natAbs+1) :=
  ⟨(z i%m).toNat,by have := Int.emod_lt (z i) hm; omega⟩
def label {m : ℤ} {w : ℕ} (p : Expr) : Node m w → Expr
  | none => p
  | some (g,_) => form cubics fun i => decode w (g i)
def residue {w : ℕ} (m : ℤ) : Node m w → Vec
  | none => reduce m seed
  | some (_,r) => fun i => (r i:ℕ)
def edge {w : ℕ} (m : ℤ) (hm : m≠0) (p : Expr) (x : Node m w) (u : Act w) : Option (Node m w) :=
  let s := decodeStep (dense u)
  if (s.form.sub s.quad).equal (.mul (label p x) (label p x)) then
    some (some (u.1,encR m hm (applyMap s.quad (residue m x)))) else none

def terminal {w : ℕ} (N : Expr) (A : Mat) (off : Vec) (T : ℤ) (x : Node A.det w) (e : EndCode w) : Bool :=
  let B : Map3 := fun i => form linears (out e i)
  decide (N.val seed=1 ∧ 0<val e ∧ val e≤T ∧
    (N.sub B).equal (.mul (.c (val e)) (label N x))=true ∧ applyMap B (residue A.det x)=off+A.mulVec (lift e))
def finish {w : ℕ} (N : Expr) (A : Mat) (off : Vec) (T : ℤ) (x : Node A.det w) : Bool :=
  decide (∃ e : EndCode w,terminal N A off T x e=true)

attribute [local irreducible] Expr.equal
set_option maxHeartbeats 1000000 in
theorem run_walk {w : ℕ} (m : ℤ) (hm : m≠0) (N : Expr) (as : List (Act w)) (x : Node m w) :
    walk m (label N x) (residue m x) (as.map (fun a => decodeStep (dense a))) =
    (run (edge m hm N) x as).map (fun z => (label N z,residue m z)) := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih =>
    let s := decodeStep (dense a)
    let r := applyMap s.quad (residue m x)
    let y : Node m w := some (a.1,encR m hm r)
    have re : residue m y=reduce m r := by ext i; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hm)
    by_cases h : (s.form.sub s.quad).equal (.mul (label N x) (label N x))=true
    · have he : edge m hm N x a=some y := if_pos h
      simp only [run,he,Option.bind_some,List.map_cons,walk,show (decodeStep (dense a))=s from rfl,h,if_true]
      exact (re ▸ ih y)
    · have he : edge m hm N x a=none := if_neg h
      simp only [run,he,Option.bind_none,Option.map_none,List.map_cons,walk,show (decodeStep (dense a))=s from rfl,h,if_false] <;> rfl

def cert {w : ℕ} (as : List (Act w)) (e : EndCode w) : Dense := ⟨as.map dense,out e,val e,lift e⟩
theorem certificate_test {w : ℕ} (a b c : ℤ) (A : Mat) (det : A.det≠0) (off : Vec) (T : ℤ)
    (as : List (Act w)) (e : EndCode w) :
    test a b c A off T (cert as e)=
    (run (edge A.det det (orderNorm a b c)) none as).any (fun x => terminal (orderNorm a b c) A off T x e) := by
  let N := orderNorm a b c
  let B : Map3 := fun i => form linears (out e i)
  change (match walk A.det N (reduce A.det seed) ((as.map dense).map decodeStep) with
    | none => false
    | some (g,r) => decide (N.val seed=1 ∧ 0<val e ∧ val e≤T ∧ (N.sub B).equal (.mul (.c (val e)) g)=true ∧
      applyMap B r=off+A.mulVec (lift e)))=_
  rw [List.map_map,show walk A.det N (reduce A.det seed) (List.map (decodeStep ∘ dense) as)=_ from run_walk A.det det N as none]
  cases run (edge A.det det N) none as <;> rfl

def actions {n w : ℕ} (p : Packed n w) : List (Act w) := List.ofFn fun i => (p.cubics i,p.quadratics i)
def ending {n w : ℕ} (p : Packed n w) : EndCode w := (p.output,p.value,p.lift)
theorem unpack {n w : ℕ} (p : Packed n w) : cert (actions p) (ending p)=read p := by
  unfold cert actions CubicDenseEncoding.read
  rw [List.map_ofFn]; rfl

def search (a b c : ℤ) (A : Mat) (det : A.det≠0) (off : Vec) (T : ℤ) (S : ℕ) : Bool :=
  let N := orderNorm a b c
  decide ((none : Node A.det (fieldWidth S))∈table (edge A.det det N) (finish N A off T) (steps S))

private theorem unpack_run {X : Type*} (q : Option X) (t : X → Bool)
    (h : q.any t=true) : ∃ x,q=some x ∧ t x=true := by
  cases q with
  | none => exact Bool.noConfusion h
  | some x => exact ⟨x,rfl,h⟩

attribute [local irreducible] run edge terminal finish
set_option maxHeartbeats 1000000 in
theorem search_exact {a b c : ℤ} {θ u v : ℝ} (σ : CubicOrderBalance.Signature a b c θ u v)
    (A : Mat) (off : Vec) (det : A.det≠0) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (hA : CubicIdealHeights.SmallMat ((2:ℤ)^S) A) (ho : CubicIdealHeights.Small ((2:ℤ)^S) off) (T : ℤ) (ht : T≤(2:ℤ)^S) :
    search a b c A det off T S=true ↔ ∃ y : Vec,0<(orderNorm a b c).val (off+A.mulVec y) ∧ (orderNorm a b c).val (off+A.mulVec y)≤T := by
  let N := orderNorm a b c
  unfold search
  rw [decide_eq_true_eq,table_exact]
  constructor
  · rintro ⟨as,_,x,hx,hf⟩
    unfold finish at hf; obtain ⟨e,he⟩ := of_decide_eq_true hf
    apply verify_sound (cert:= (cert as e).certificate)
    change test a b c A off T (cert as e)=true
    rw [certificate_test _ _ _ _ det, hx]; exact he
  · intro h
    have ok := (CubicShortCertificates.exact σ A off det S ha hb hc hA ho T ht).mpr h
    obtain ⟨f,hf⟩ := of_decide_eq_true ok
    let p := (fieldsEquiv (steps S) (fieldWidth S)).symm f
    let as := actions p
    let e := ending p
    have good : test a b c A off T (cert as e)=true := by simpa only [as,e,unpack] using hf
    rw [certificate_test _ _ _ _ det] at good

    obtain ⟨x,he,hf⟩ := unpack_run _ _ good
    refine ⟨as,List.length_ofFn,x,he,?_⟩
    unfold finish
    exact decide_eq_true (show ∃ q : EndCode (fieldWidth S),terminal (orderNorm a b c) A off T x q=true from ⟨e,hf⟩)
end CubicNormStateSearch
namespace CubicNormWork
open CubicNormCertificates CubicNormStateSearch CubicDenseEncoding CubicShortCertificates CubicCertificateLattice
open CubicDenseCertificates CubicNormNormalization CubicBalancedGenerators CubicIdealHeights CubicFiniteHorizon
local instance (w : ℕ) : Fintype (WInt w) := inferInstanceAs (Fintype (Fin (2^(w+2))))
local instance (w : ℕ) : DecidableEq (WInt w) := inferInstanceAs (DecidableEq (Fin (2^(w+2))))
theorem alphabet (w : ℕ) : Fintype.card (Act w)=2^(28*(w+2)) ∧ Fintype.card (EndCode w)=2^(13*(w+2)) := by
  simp only [Act, EndCode,WInt,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_mul,←pow_add]
  constructor <;> congr 1 <;> ring
theorem states (m : ℤ) (w : ℕ) :
    Fintype.card (Node m w)=2^(10*(w+2))*(m.natAbs+1)^3+1 := by
  simp only [Node,WInt,Fintype.card_option,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_mul]
  rw [Nat.mul_comm (w+2) 10]

theorem modulus {S : ℕ} (A : Mat) (hA : SmallMat ((2:ℤ)^S) A) : A.det.natAbs≤2^(3*S+3) := by
  have h := CubicTranslationHeight.det_bound A (by positivity : (0:ℤ)≤2^S) hA
  have large : (2:ℤ)^(3*S+3)=((2:ℤ)^S)^3*8 := by rw [Nat.mul_comm 3 S,pow_add,pow_mul]; norm_num
  have hb : |A.det|≤(2:ℤ)^(3*S+3) := by rw [large]; nlinarith only [h,pow_nonneg (by positivity : (0:ℤ)≤2^S) 3]
  exact_mod_cast (show (A.det.natAbs:ℤ)≤(2:ℤ)^(3*S+3) by simpa using hb)

theorem state_bound {S : ℕ} (A : Mat) (hA : SmallMat ((2:ℤ)^S) A) (w : ℕ) :
    Fintype.card (Node A.det w)≤2^(10*(w+2)+9*S+13) := by
  have hm := modulus A hA
  have hp : 1≤2^(3*S+3) := Nat.one_le_pow _ _ (by decide)
  have hh : A.det.natAbs+1≤2^(3*S+4) := by rw [show 3*S+4=3*S+3+1 by omega,pow_succ]; omega
  rw [states]
  have he : 2^(10*(w+2))*(2^(3*S+4))^3=2^(10*(w+2)+9*S+12) := by rw [←pow_mul,←pow_add]; congr 1; ring
  have bound := Nat.mul_le_mul_left (2^(10*(w+2))) (Nat.pow_le_pow_left hh 3)
  rw [he] at bound
  rw [show 10*(w+2)+9*S+13=10*(w+2)+9*S+12+1 by omega,pow_succ (2:ℕ) (10*(w+2)+9*S+12)]
  have : 1≤2^(10*(w+2)+9*S+12) := Nat.one_le_pow _ _ (by decide)
  omega

/-- All local predicate positions in the backwards table, with target scans included. -/
abbrev Slots (k : ℕ) (m : ℤ) (w : ℕ) :=
  (Fin k × Node m w × Act w × Node m w) ⊕ (Node m w × EndCode w)
theorem sweep_size (k w : ℕ) (m : ℤ) :
    Fintype.card (Slots k m w)=k*(Fintype.card (Node m w))^2*2^(28*(w+2))+
      Fintype.card (Node m w)*2^(13*(w+2)) := by
  simp only [Slots,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,(alphabet w).1,(alphabet w).2]; ring

theorem sweep_bound (S : ℕ) (A : Mat) (hA : SmallMat ((2:ℤ)^S) A) :
    Fintype.card (Slots (steps S) A.det (fieldWidth S))≤2^(63523*S+345040) := by
  let w := fieldWidth S
  let d := 10*(w+2)+9*S+13
  have hN := state_bound A hA w
  have hstep : steps S≤2^(S+9) := by
    have hge : S+1≤2^S := Nat.lt_two_pow_self
    unfold steps; rw [pow_add]; norm_num; omega
  have bound₁ := Nat.mul_le_mul_right (2^(28*(w+2))) (Nat.mul_le_mul hstep (Nat.pow_le_pow_left hN 2))
  have bound₂ := Nat.mul_le_mul_right (2^(13*(w+2))) hN
  change _ ≤ 2^(S+9)*(2^d)^2*2^(28*(w+2)) at bound₁
  change _ ≤ 2^d*2^(13*(w+2)) at bound₂
  rw [←pow_mul,←pow_add,←pow_add] at bound₁
  rw [←pow_add] at bound₂
  have e₁ : S+9+d*2+28*(w+2)≤63523*S+345039 := by unfold d w fieldWidth transportWidth CubicBalancedGenerators.width; omega
  have e₂ : d+13*(w+2)≤63523*S+345039 := by unfold d w fieldWidth transportWidth CubicBalancedGenerators.width; omega
  rw [sweep_size]
  have h₁ := bound₁.trans (Nat.pow_le_pow_right (by decide : 0<2) e₁)
  have h₂ := bound₂.trans (Nat.pow_le_pow_right (by decide : 0<2) e₂)
  rw [show 63523*S+345040=63523*S+345039+1 by omega,pow_succ (2:ℕ) (63523*S+345039)]
  change _+_≤_
  exact (Nat.add_le_add h₁ h₂).trans_eq (Nat.mul_two _).symm
end CubicNormWork
namespace CubicRawNorm
open CubicOrderBalance CubicIrreducibleOrder CubicNormCertificates CubicDenseCertificates CubicCertificateLattice
open CubicNormStateSearch CubicShortCertificates CubicIdealHeights Polynomial

def discr (a b c : ℤ) := c^2*b^2+4*b^3-4*c^3*a-27*a^2-18*a*b*c

private theorem real_root (a b c : ℝ) : ∃ t : ℝ,t^3=a+b*t+c*t^2 := by
  let R := 1+|a|+|b|+|c|
  have hR : 1≤R := by dsimp [R]; linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c]
  have hR0 : 0≤R := (by norm_num : (0:ℝ)≤1).trans hR
  have hR2 : 1≤R^2 := one_le_pow₀ hR
  have hb : |b| *R≤|b| *R^2 := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hR0 (sub_nonneg.mpr hR)]) (abs_nonneg b)
  have ha : |a|≤|a| *R^2 := by simpa using mul_le_mul_of_nonneg_left hR2 (abs_nonneg a)
  have H : |a|+|b| *R+|c| *R^2≤R^3 := by
    have he : (|a|+|b|+|c|)*R^2=(R-1)*R^2 := by congr 1; dsimp [R]; ring
    nlinarith only [ha,hb,he,sq_nonneg R]
  let f (t : ℝ) := t^3-(a+b*t+c*t^2)
  have L : f (-R)≤0 := by
    dsimp only [f]; nlinarith only [H,neg_le_abs a,mul_le_mul_of_nonneg_right (le_abs_self b) hR0,mul_le_mul_of_nonneg_right (neg_le_abs c) (sq_nonneg R)]
  have U : 0≤f R := by
    dsimp only [f]; nlinarith only [H,le_abs_self a,mul_le_mul_of_nonneg_right (le_abs_self b) hR0,mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg R)]
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show -R≤R by linarith) hc.continuousOn (show (0:ℝ)∈Set.Icc (f (-R)) (f R) from ⟨L,U⟩)
  exact ⟨t,sub_eq_zero.mp ht⟩

theorem signature (a b c : ℤ) (hi : Irreducible (defining a b c)) (disc : discr a b c<0) :
    ∃ t u v : ℝ,Signature a b c t u v := by
  obtain ⟨t,ht⟩ := real_root (a:ℝ) b c
  let u : ℝ := (c-t)/2
  let g : ℝ := -b-2*t*u-u^2
  have cc : (c:ℝ)=t+2*u := by dsimp [u]; ring
  have bb : (b:ℝ)= -(2*t*u+u^2+g) := by dsimp [g]; ring
  have aa : (a:ℝ)=t*(u^2+g) := by rw [bb,cc] at ht; linarith only [ht]
  have de : (discr a b c:ℝ)= -4*g*((t-u)^2+g)^2 := by unfold discr; push_cast; rw [aa,bb,cc]; ring
  have dneg : (discr a b c:ℝ)<0 := by exact_mod_cast disc
  have hg : 0<g := by
    by_contra! hn; rw [de] at dneg
    exact (not_lt_of_ge (mul_nonneg (by linarith : 0≤ -4*g) (sq_nonneg _))) dneg
  refine ⟨t,u,Real.sqrt g,Real.sqrt_pos.mpr hg,?_,?_,cc,independent a b c t hi ht⟩
  · rwa [Real.sq_sqrt hg.le]
  · rwa [Real.sq_sqrt hg.le]

theorem decision (a b c : ℤ) (hi : Irreducible (defining a b c)) (hd : discr a b c<0)
    (A : Mat) (off : Vec) (det : A.det≠0) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (hA : SmallMat ((2:ℤ)^S) A) (ho : Small ((2:ℤ)^S) off) (T : ℤ) (ht : T≤(2:ℤ)^S) :
    search a b c A det off T S=true ↔ ∃ y : Vec,0<(orderNorm a b c).val (off+A.mulVec y) ∧ (orderNorm a b c).val (off+A.mulVec y)≤T := by
  obtain ⟨_,_,_,sig⟩ := signature a b c hi hd
  exact search_exact sig A off det S ha hb hc hA ho T ht
end CubicRawNorm
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let claims : List Name := [`CubicFiniteHorizon.table_exact,
    `CubicNormStateSearch.run_walk,
    `CubicNormStateSearch.certificate_test,
    `CubicNormStateSearch.unpack,
    `CubicNormStateSearch.search_exact,
    `CubicNormWork.alphabet,
    `CubicNormWork.states,
    `CubicNormWork.modulus,
    `CubicNormWork.state_bound,
    `CubicNormWork.sweep_size,
    `CubicNormWork.sweep_bound,
    `CubicRawNorm.signature,
    `CubicRawNorm.decision]
  for k in claims do
    unless env.contains k do throwError "missing declaration {k}"
  let (_, result) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
