import CubicBoundedNorm
namespace CubicGateArithmetic
abbrev Word := List Bool
def bit : Bool → ℕ | false => 0 | true => 1
def value : Word → ℕ | [] => 0 | b::w => bit b+2*value w
/-- A gate evaluation returns its output and the number of gates executed. -/
abbrev Count (α : Type) := α × ℕ
def bind (a : Count α) (f : α → Count β) : Count β := let b := f a.1; (b.1,a.2+b.2)
def gate (g : Bool → Bool → Bool) (a b : Bool) : Count Bool := (g a b,1)
def full (a b c : Bool) : Count (Bool × Bool) :=
  bind (gate xor a b) fun u => bind (gate xor u c) fun s =>
  bind (gate and a b) fun p => bind (gate and u c) fun q =>
  bind (gate or p q) fun carry => ((s,carry),0)
theorem full_spec (a b c : Bool) : bit (full a b c).1.1 + 2*bit (full a b c).1.2=bit a+bit b+bit c ∧ (full a b c).2=5 := by
  cases a <;> cases b <;> cases c <;> decide

def plus (x y : Word) (carry : Bool) : Count Word :=
  match x,y with
  | [],[] => ([carry],0)
  | a::as,[] => let d := full a false carry; let r := plus as [] d.1.2; (d.1.1::r.1,d.2+r.2)
  | [],b::bs => let d := full false b carry; let r := plus [] bs d.1.2; (d.1.1::r.1,d.2+r.2)
  | a::as,b::bs => let d := full a b carry; let r := plus as bs d.1.2; (d.1.1::r.1,d.2+r.2)

theorem plus_spec (x y : Word) (c : Bool) :
    value (plus x y c).1=value x+value y+bit c ∧
    (plus x y c).1.length=max x.length y.length+1 ∧ (plus x y c).2=5*max x.length y.length := by
  induction x,y,c using plus.induct with
  | case1 c => simp [plus,value]
  | case2 c a as d ih =>
    dsimp only [d] at ih
    have h := full_spec a false c
    simp only [plus,value,List.length_cons,List.length_nil,Nat.max_zero] at ih ⊢
    simp only [show bit false=0 from rfl] at h
    omega
  | case3 c b bs d ih =>
    dsimp only [d] at ih
    have h := full_spec false b c
    simp only [plus,value,List.length_cons,List.length_nil,Nat.zero_max] at ih ⊢
    simp only [show bit false=0 from rfl] at h
    omega
  | case4 c a as b bs d ih =>
    dsimp only [d] at ih
    have h := full_spec a b c
    simp only [plus,value,List.length_cons,Nat.add_max_add_right] at ih ⊢
    omega

def mask (b : Bool) : Word → Count Word
  | [] => ([],0)
  | h::t => let g := gate and b h; let r := mask b t; (g.1::r.1,g.2+r.2)
theorem mask_spec (b : Bool) (x : Word) : value (mask b x).1=bit b*value x ∧
    (mask b x).1.length=x.length ∧ (mask b x).2=x.length := by
  induction x with
  | nil => simp [mask,value]
  | cons h t ih => cases b <;> cases h <;> simp_all [mask,gate,value,bit,Nat.add_comm]

def product (x y : Word) : Count Word :=
  match x with
  | [] => ([],0)
  | a::as =>
    let z := product as y
    let m := mask a y
    let s := plus m.1 (false::z.1) false
    (s.1,z.2+m.2+s.2)
theorem product_spec (x y : Word) :
    value (product x y).1=value x*value y ∧
    (product x y).1.length≤2*x.length+y.length ∧
    (product x y).2≤12*x.length*(x.length+y.length+1) := by
  induction x with
  | nil => simp [product,value]
  | cons a xs ih =>
    have m := mask_spec a y
    have s := plus_spec (mask a y).1 (false::(product xs y).1) false
    simp only [product,List.length_cons,value,bit,Nat.zero_add,Nat.add_zero] at s ⊢
    rw [m.1,ih.1] at s
    refine ⟨s.1.trans (by cases a <;> simp [bit] <;> ring),?_,?_⟩
    · rw [s.2.1,m.2.1]; omega
    · rw [s.2.2,m.2.1,m.2.2]
      have h : max y.length ((product xs y).1.length+1)≤2*xs.length+y.length+1 := by omega
      nlinarith only [ih.2.2,h,Nat.zero_le xs.length,Nat.zero_le y.length]

/-- Borrow out for the difference b-a-c. -/
def borrow (a b c : Bool) : Count Bool :=
  bind (gate (fun a b => a && !b) a b) fun ab =>
  bind (gate (fun a b => a == b) a b) fun eq =>
  bind (gate and eq c) fun cc => gate or ab cc
def leq (x y : Word) (carry : Bool) : Count Bool :=
  match x,y with
  | [],[] => (!carry,1)
  | a::as,[] => let d := borrow a false carry; let r := leq as [] d.1; (r.1,d.2+r.2)
  | [],b::bs => let d := borrow false b carry; let r := leq [] bs d.1; (r.1,d.2+r.2)
  | a::as,b::bs => let d := borrow a b carry; let r := leq as bs d.1; (r.1,d.2+r.2)
theorem leq_spec (x y : Word) (c : Bool) :
    ((leq x y c).1=true ↔ value x+bit c≤value y) ∧ (leq x y c).2=4*max x.length y.length+1 := by
  induction x,y,c using leq.induct with
  | case1 c => cases c <;> simp [leq,value,bit]
  | case2 c a as d ih =>
    dsimp only [d] at ih
    simp only [leq,value,List.length_cons,List.length_nil,Nat.max_zero] at ih ⊢
    cases a <;> cases c <;> simp_all [borrow,gate,bind,bit] <;> omega
  | case3 c b bs d ih =>
    dsimp only [d] at ih
    simp only [leq,value,List.length_cons,List.length_nil,Nat.zero_max] at ih ⊢
    cases b <;> cases c <;> simp_all [borrow,gate,bind,bit] <;> omega
  | case4 c a as b bs d ih =>
    dsimp only [d] at ih
    simp only [leq,value,List.length_cons,Nat.add_max_add_right] at ih ⊢
    cases a <;> cases b <;> cases c <;> simp_all [borrow,gate,bind,bit] <;> omega
end CubicGateArithmetic
namespace CubicSignedGates
open CubicGateArithmetic
abbrev ZWord := Word × Word
def val (x : ZWord) : ℤ := (value x.1:ℤ)-(value x.2:ℤ)
def width (x : ZWord) := max x.1.length x.2.length
def add (x y : ZWord) : Count ZWord :=
  let p := plus x.1 y.1 false; let q := plus x.2 y.2 false; ((p.1,q.1),p.2+q.2)
theorem add_spec (x y : ZWord) : val (add x y).1=val x+val y ∧
    width (add x y).1≤ max (width x) (width y)+1 ∧ (add x y).2≤10*max (width x) (width y) := by
  have p := plus_spec x.1 y.1 false; have q := plus_spec x.2 y.2 false
  simp only [add,val,width,p.1,p.2.1,p.2.2,q.1,q.2.1,q.2.2,bit,add_zero,Nat.cast_add]
  exact ⟨by ring,by omega,by omega⟩
def mul (x y : ZWord) : Count ZWord :=
  let pp := product x.1 y.1; let mm := product x.2 y.2
  let pm := product x.1 y.2; let mp := product x.2 y.1
  let p := plus pp.1 mm.1 false; let q := plus pm.1 mp.1 false
  ((p.1,q.1),pp.2+mm.2+pm.2+mp.2+p.2+q.2)
theorem mul_spec (x y : ZWord) (B : ℕ) (hx : width x≤B) (hy : width y≤B) :
    val (mul x y).1=val x*val y ∧ width (mul x y).1≤3*B+1 ∧ (mul x y).2≤150*(B+1)^2 := by
  have hp := plus_spec (product x.1 y.1).1 (product x.2 y.2).1 false
  have hm := plus_spec (product x.1 y.2).1 (product x.2 y.1).1 false
  have localB (a b : Word) (ha : a.length≤B) (hb : b.length≤B) :
      (product a b).1.length≤3*B ∧ (product a b).2≤12*B*(2*B+1) := by
    have H := product_spec a b
    exact ⟨by omega,H.2.2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 12 ha) (by omega))⟩
  simp only [width,max_le_iff] at hx hy
  have pp := localB _ _ hx.1 hy.1; have nn := localB _ _ hx.2 hy.2
  have pn := localB _ _ hx.1 hy.2; have np := localB _ _ hx.2 hy.1
  simp only [mul,val,width,hp.1,hm.1,hp.2.1,hm.2.1,hp.2.2,hm.2.2,bit,Nat.add_zero,
    fun a b => (product_spec a b).1,Nat.cast_add,Nat.cast_mul]
  refine ⟨by ring,by omega,?_⟩
  have H : 5*max (product x.1 y.1).1.length (product x.2 y.2).1.length +
      5*max (product x.1 y.2).1.length (product x.2 y.1).1.length≤30*B := by omega
  nlinarith only [H,pp.2,nn.2,pn.2,np.2,Nat.zero_le B,Nat.zero_le (B^2)]

def le (x y : ZWord) : Count Bool :=
  let p := plus x.1 y.2 false; let q := plus y.1 x.2 false; let r := leq p.1 q.1 false
  (r.1,p.2+q.2+r.2)
theorem le_spec (x y : ZWord) : ((le x y).1=true ↔ val x≤val y) ∧
    (le x y).2≤14*max (width x) (width y)+5 := by
  have p := plus_spec x.1 y.2 false; have q := plus_spec y.1 x.2 false
  have r := leq_spec (plus x.1 y.2 false).1 (plus y.1 x.2 false).1 false
  simp only [le,r.1,r.2,p.1,q.1,p.2.1,q.2.1,p.2.2,q.2.2,val,width,bit,Nat.add_zero]
  exact ⟨by omega,by omega⟩

def binary : ℕ → ℕ → Word
  | 0,_ => []
  | w+1,n => (n%2=1)::binary w (n/2)
theorem binary_spec (w n : ℕ) (h : n<2^w) : value (binary w n)=n ∧ (binary w n).length=w := by
  induction w generalizing n with
  | zero => simp only [pow_zero] at h; simp [binary,value,show n=0 by omega]
  | succ w ih =>
    rw [pow_succ] at h
    have hh := ih (n/2) (by omega)
    simp only [binary,value,List.length_cons,hh.1,hh.2,and_true]
    by_cases he : n%2=1 <;> simp [he,bit] <;> omega
def encode (w : ℕ) (z : ℤ) : ZWord := (binary w z.toNat,binary w (-z).toNat)
theorem encode_spec (w : ℕ) (z : ℤ) (h : z.natAbs<2^w) : val (encode w z)=z ∧ width (encode w z)=w := by
  have p := binary_spec w z.toNat (by omega)
  have q := binary_spec w (-z).toNat (by omega)
  simp only [val,encode,width,p.1,p.2,q.1,q.2,max_self,and_true]; omega
end CubicSignedGates
namespace CubicGateFormulas
open CubicGateArithmetic CubicSignedGates
variable {ι : Type}
inductive T (ι : Type) where
  | input (i : ι)
  | zero | one
  | neg (p : T ι)
  | add (p q : T ι) | mul (p q : T ι)
def T.int (x : ι → ℤ) : T ι → ℤ
  | .input i => x i | .zero => 0 | .one => 1
  | .neg t => -(t.int x) | .add p q => p.int x+q.int x | .mul p q => p.int x*q.int x
def T.bits (x : ι → ZWord) : T ι → Count ZWord
  | .input i => (x i,0) | .zero => (([],[]),0) | .one => (([true],[]),0)
  | .neg t => CubicGateArithmetic.bind (t.bits x) fun v => ((v.2,v.1),0)
  | .add p q => CubicGateArithmetic.bind (p.bits x) fun l => CubicGateArithmetic.bind (q.bits x) fun r => CubicSignedGates.add l r
  | .mul p q => CubicGateArithmetic.bind (p.bits x) fun l => CubicGateArithmetic.bind (q.bits x) fun r => CubicSignedGates.mul l r
def T.size : T ι → ℕ
  | .input _ | .zero | .one => 1
  | .neg p => p.size
  | .add p q | .mul p q => 4*(p.size+q.size+1)
def T.work : T ι → ℕ
  | .input _ | .zero | .one => 0
  | .neg p => p.work
  | .add p q | .mul p q => p.work+q.work+150*(p.size+q.size+1)^2

attribute [local irreducible] CubicSignedGates.add CubicSignedGates.mul CubicSignedGates.le val width
set_option maxHeartbeats 1000000 in
theorem arithmetic (t : T ι) (x : ι → ZWord) (B : ℕ) (h : ∀ i,width (x i)≤B) :
    val (t.bits x).1=t.int (fun i => val (x i)) ∧ width (t.bits x).1≤t.size*(B+1) ∧
      (t.bits x).2≤t.work*(B+1)^2 := by
  induction t with
  | input i => simp [T.bits,T.int,T.size,T.work]; have := h i; omega
  | zero => simp [T.bits,T.int,T.size,T.work,val,width,value]
  | one => simp [T.bits,T.int,T.size,T.work,val,width,value,bit]
  | neg p ih => simp only [T.bits,CubicGateArithmetic.bind,T.int,T.size,T.work,add_zero]
                exact ⟨by rw [←ih.1]; unfold val; ring,by simpa [width,max_comm] using ih.2.1,ih.2.2⟩
  | add p q ip iq | mul p q ip iq =>
    let D := (p.size+q.size)*(B+1)
    have h₁ : width (p.bits x).1≤D := ip.2.1.trans (Nat.mul_le_mul_right _ (by omega))
    have h₂ : width (q.bits x).1≤D := iq.2.1.trans (Nat.mul_le_mul_right _ (by omega))
    have out : 3*D+1≤4*(p.size+q.size+1)*(B+1) := by dsimp [D]; nlinarith
    have dd : D+1≤(p.size+q.size+1)*(B+1) := by dsimp [D]; nlinarith
    have cap := Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left dd 2)
    rw [mul_pow] at cap
    have final (c : ℕ) (hc : c≤150*(D+1)^2) :
        (p.bits x).2+((q.bits x).2+c)≤(p.work+q.work+150*(p.size+q.size+1)^2)*(B+1)^2 := by
      rw [add_mul,add_mul]; have hh := hc.trans cap; nlinarith only [ip.2.2,iq.2.2,hh]
    have hm : max (width (p.bits x).1) (width (q.bits x).1)≤D := max_le h₁ h₂
    have aspec := add_spec (p.bits x).1 (q.bits x).1
    have aw : width (add (p.bits x).1 (q.bits x).1).1≤4*(p.size+q.size+1)*(B+1) := aspec.2.1.trans (by omega)
    have ac : (add (p.bits x).1 (q.bits x).1).2≤150*(D+1)^2 := aspec.2.2.trans (by nlinarith [Nat.zero_le (D^2)])
    first
    | exact ⟨aspec.1.trans (congrArg₂ (·+·) ip.1 iq.1),
        aw,final _ ac⟩
    | exact ⟨(mul_spec _ _ D h₁ h₂).1.trans (congrArg₂ (·*·) ip.1 iq.1),
        (mul_spec _ _ D h₁ h₂).2.1.trans out,final _ (mul_spec _ _ D h₁ h₂).2.2⟩

inductive F (ι : Type) where
  | yes
  | le (p q : T ι)
  | both (a b : F ι) | either (a b : F ι)
  | neg (a : F ι)
def F.int (x : ι → ℤ) : F ι → Bool
  | .yes => true | .le p q => decide (p.int x≤q.int x)
  | .both a b => a.int x && b.int x | .either a b => a.int x || b.int x | .neg a => !(a.int x)
def F.bits (x : ι → ZWord) : F ι → Count Bool
  | .yes => (true,0)
  | .le p q => CubicGateArithmetic.bind (p.bits x) fun a => CubicGateArithmetic.bind (q.bits x) fun b => CubicSignedGates.le a b
  | .both a b => CubicGateArithmetic.bind (a.bits x) fun p => CubicGateArithmetic.bind (b.bits x) fun q => gate and p q
  | .either a b => CubicGateArithmetic.bind (a.bits x) fun p => CubicGateArithmetic.bind (b.bits x) fun q => gate or p q
  | .neg a => CubicGateArithmetic.bind (a.bits x) fun p => (!p,1)
def F.work : F ι → ℕ
  | .yes => 0 | .le p q => p.work+q.work+20*(p.size+q.size+1)
  | .both a b | .either a b => a.work+b.work+1 | .neg a => a.work+1

theorem formula (f : F ι) (x : ι → ZWord) (B : ℕ) (h : ∀ i,width (x i)≤B) :
    (f.bits x).1=f.int (fun i => val (x i)) ∧ (f.bits x).2≤f.work*(B+1)^2 := by
  have bpos : 1≤(B+1)^2 := one_le_pow₀ (by omega)
  induction f with
  | yes => simp [F.bits,F.int,F.work]
  | le p q =>
    have hp := arithmetic p x B h; have hq := arithmetic q x B h
    have hl := le_spec (p.bits x).1 (q.bits x).1
    simp only [F.bits,CubicGateArithmetic.bind,F.int,F.work,add_mul]
    constructor
    · apply Bool.eq_iff_iff.mpr; rw [hl.1,decide_eq_true_eq,hp.1,hq.1]
    · have bound : max (width (p.bits x).1) (width (q.bits x).1)≤(p.size+q.size)*(B+1) := by
        apply max_le
        · exact hp.2.1.trans (Nat.mul_le_mul_right _ (by omega))
        · exact hq.2.1.trans (Nat.mul_le_mul_right _ (by omega))
      have hh : B+1≤(B+1)^2 := by nlinarith
      have dom := Nat.mul_le_mul_left (p.size+q.size) hh
      nlinarith only [hp.2.2,hq.2.2,hl.2,bound,dom,bpos]
  | neg p ih => simp only [F.bits,F.int,CubicGateArithmetic.bind,F.work,ih.1,add_mul,one_mul,true_and]; exact Nat.add_le_add ih.2 bpos
  | both p q ip iq | either p q ip iq =>
    simp only [F.bits,F.int,CubicGateArithmetic.bind,gate,F.work,ip.1,iq.1,add_mul,one_mul,true_and]; omega
def eq (p q : T ι) : F ι := .both (.le p q) (.le q p)
theorem eq_int (p q : T ι) (x : ι → ℤ) : (eq p q).int x=true ↔ p.int x=q.int x := by simp only [eq,F.int,Bool.and_eq_true,decide_eq_true_eq]; exact le_antisymm_iff.symm
def allF (l : List (F ι)) : F ι := l.foldr F.both F.yes
theorem all_int (l : List (F ι)) (x : ι → ℤ) : (allF l).int x=true ↔ ∀ p∈l,p.int x=true := by
  induction l with
  | nil => simp [allF,F.int]
  | cons p ps ih => simpa only [allF,List.foldr_cons,F.int,Bool.and_eq_true,List.forall_mem_cons] using and_congr_right (fun _ : p.int x=true => ih)
end CubicGateFormulas
namespace CubicSymbolicChecks
open CubicGateFormulas CubicNormCertificates CubicDenseCertificates
variable {ι : Type}
inductive P (ι : Type) where
  | coeff (t : T ι) | var (i : Fin 3) | add (f g : P ι) | mul (f g : P ι)
def inst (x : ι → ℤ) : P ι → Expr
  | .coeff t => .c (t.int x) | .var i => .var i | .add f g => .add (inst x f) (inst x g) | .mul f g => .mul (inst x f) (inst x g)
def atVec (v : Fin 3 → T ι) : P ι → T ι
  | .coeff t => t | .var i => v i | .add f g => .add (atVec v f) (atVec v g) | .mul f g => .mul (atVec v f) (atVec v g)
theorem atVec_spec (p : P ι) (v : Fin 3 → T ι) (x : ι → ℤ) :
    (atVec v p).int x=(inst x p).val (fun i => (v i).int x) := by induction p <;> simp_all [atVec,inst,T.int,Expr.val]
def sub (s : Fin 3 → P ι) : P ι → P ι
  | .coeff t => .coeff t | .var i => s i | .add f g => .add (sub s f) (sub s g) | .mul f g => .mul (sub s f) (sub s g)
theorem sub_spec (p : P ι) (s : Fin 3 → P ι) (x : ι → ℤ) :
    inst x (sub s p)=(inst x p).sub (fun i => inst x (s i)) := by induction p <;> simp_all [sub,inst,Expr.sub]

abbrev L (ι : Type) := List (Key × T ι)
def listInst (x : ι → ℤ) (l : L ι) : Terms := l.map fun t => (t.1,t.2.int x)
def prod (a b : L ι) : L ι := a.flatMap fun u => b.map fun v => (plusKey u.1 v.1,T.mul u.2 v.2)
theorem prod_spec (a b : L ι) (x : ι → ℤ) : listInst x (prod a b)=times (listInst x a) (listInst x b) := by
  simp [listInst,prod,times,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,T.int]
def expansion : P ι → L ι
  | .coeff t => [((0,0,0),t)]
  | .var i => [(![(1,0,0),(0,1,0),(0,0,1)] i,.one)]
  | .add f g => expansion f ++ expansion g
  | .mul f g => prod (expansion f) (expansion g)
theorem expansion_spec (p : P ι) (x : ι → ℤ) : listInst x (expansion p)=(inst x p).expand := by
  induction p with
  | coeff t => rfl
  | var i => rfl
  | add p q hp hq => simpa only [expansion,inst,Expr.expand,listInst,List.map_append] using congrArg₂ List.append hp hq
  | mul p q hp hq => simp only [expansion,prod_spec,hp,hq,inst,Expr.expand]
def obs (l : L ι) (k : Key) : T ι := l.foldr (fun t q => if t.1=k then .add t.2 q else q) .zero
theorem obs_spec (l : L ι) (k : Key) (x : ι → ℤ) : (obs l k).int x=coeff (listInst x l) k := by
  induction l with
  | nil => simp [obs,T.int,listInst,coeff]
  | cons a l ih =>
    change (if a.1=k then T.add a.2 (obs l k) else obs l k).int x=(if a.1=k then a.2.int x else 0)+coeff (listInst x l) k
    split <;> simp [*,T.int]
def identity (p q : P ι) : F ι :=
  let a := expansion p; let b := expansion q
  allF ((a++b).map fun t => CubicGateFormulas.eq (obs a t.1) (obs b t.1))
theorem identity_spec (p q : P ι) (x : ι → ℤ) : (identity p q).int x=true ↔ (inst x p).equal (inst x q)=true := by
  let a := expansion p; let b := expansion q
  have supp (k : Key) : k∈support (listInst x a++listInst x b) ↔ ∃ t∈a++b,t.1=k := by
    change k∈((listInst x a++listInst x b).map Prod.fst).toFinset ↔ _
    simp only [listInst,List.map_append,List.map_map,Function.comp_def,List.mem_toFinset,List.mem_append,List.mem_map]
    aesop
  rw [identity,all_int]
  change _ ↔ decide (∀ k∈support ((inst x p).expand++(inst x q).expand),_) = true
  rw [decide_eq_true_eq,←expansion_spec,←expansion_spec]
  constructor
  · intro h k hk; obtain ⟨t,ht,rfl⟩ := (supp k).mp hk
    have hv := h _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    simpa only [eq_int,obs_spec] using hv
  · intro h z hz; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    rw [eq_int,obs_spec,obs_spec]; exact h _ ((supp _).mpr ⟨t,ht,rfl⟩)

open private CubicDenseCertificates.power CubicDenseCertificates.term CubicDenseCertificates.detExpr from CubicDenseCertificates
def powerP (p : P ι) : ℕ → P ι | 0 => .coeff .one | n+1 => .mul p (powerP p n)
theorem power_spec (p : P ι) (n : ℕ) (x : ι → ℤ) : inst x (powerP p n)=CubicDenseCertificates.power (inst x p) n := by induction n <;> simp_all [inst,powerP,CubicDenseCertificates.power,T.int]
def mono (k : Key) (a : T ι) : P ι :=
  .mul (.coeff a) (.mul (powerP (.var 0) k.1) (.mul (powerP (.var 1) k.2.1) (powerP (.var 2) k.2.2)))
def dense {d : ℕ} (keys : Fin d → Key) (a : Fin d → T ι) : P ι :=
  (List.ofFn fun i => mono (keys i) (a i)).foldr .add (.coeff .zero)
theorem dense_spec {d : ℕ} (keys : Fin d → Key) (a : Fin d → T ι) (x : ι → ℤ) :
    inst x (dense keys a)=form keys (fun i => (a i).int x) := by
  have hh (l : List (P ι)) : inst x (l.foldr .add (.coeff .zero))=(l.map (inst x)).foldr .add (.c 0) := by
    induction l with
    | nil => rfl
    | cons p ps ih => simp [inst,ih]
  simp [dense,form,hh,List.map_ofFn,Function.comp_def,mono,inst,power_spec,CubicDenseCertificates.term]
def detP (M : Fin 3 → Fin 3 → P ι) : P ι :=
  let t (i j k : Fin 3) := P.mul (M 0 i) (.mul (M 1 j) (M 2 k))
  .add (.add (t 0 1 2) (.add (t 1 2 0) (t 2 0 1))) (.mul (.coeff (.neg .one)) (.add (t 2 1 0) (.add (t 1 0 2) (t 0 2 1))))
def order (a b c : T ι) : P ι := detP (columns .add .mul (.coeff a) (.coeff b) (.coeff c) .var)
theorem order_spec (a b c : T ι) (x : ι → ℤ) : inst x (order a b c)=orderNorm (a.int x) (b.int x) (c.int x) := by rfl
end CubicSymbolicChecks
namespace CubicModAgreement
theorem cert {x r m k : ℤ} (hm : m≠0) (hr : 0≤r) (hu : r< m ∨ r< -m) (eq : x=r+m*k) : x%m=r := by
  rw [eq,Int.add_mul_emod_self_left]
  rcases hu with h|h
  · exact Int.emod_eq_of_lt hr h
  · rw [←Int.emod_neg]; exact Int.emod_eq_of_lt hr h
theorem canonical (x m : ℤ) (hm : m≠0) :
    0≤x%m ∧ (x%m< m ∨ x%m< -m) ∧ x=x%m+m*(x/m) ∧ (x/m).natAbs≤x.natAbs := by
  have h := Int.emod_lt x hm
  exact ⟨Int.emod_nonneg _ hm,by omega,(Int.emod_add_ediv ..).symm,Int.natAbs_ediv_le_natAbs ..⟩
end CubicModAgreement
namespace CubicNormGates
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicGateFormulas CubicSymbolicChecks
open CubicSignedGates CubicGateArithmetic
inductive Pin where
  | a | b | c | ceiling | claimed
  | matrix (i j : Fin 3) | offset (i : Fin 3) | coeff (i : Fin 10) | old (i : Fin 10)
  | quad (i : Fin 3) (j : Fin 6) | here (i : Fin 3) | after (i : Fin 3) | quotient (i : Fin 3)
  | output (i j : Fin 3) | lift (i : Fin 3)
deriving DecidableEq
abbrev env := Pin → ℤ
abbrev v (i : Pin) : T Pin := .input i
def det (M : Fin 3 → Fin 3 → T Pin) : T Pin :=
  let t (i j k : Fin 3) := T.mul (M 0 i) (.mul (M 1 j) (M 2 k))
  .add (.add (t 0 1 2) (.add (t 1 2 0) (t 2 0 1))) (.neg (.add (t 2 1 0) (.add (t 1 0 2) (t 0 2 1))))
def mat (x : env) : Mat := fun i j => x (.matrix i j)
def d : T Pin := det fun i j => v (.matrix i j)
theorem det_spec (x : env) : d.int x=(mat x).det := by simp [d,det,mat,v,T.int,Matrix.det_fin_three]; ring
def all3 (p : Fin 3 → F Pin) : F Pin := .both (p 0) (.both (p 1) (p 2))
theorem all3_spec (p : Fin 3 → F Pin) (x : env) : (all3 p).int x=true ↔ ∀ i,(p i).int x=true := by
  simp only [all3,F.int,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b,c⟩ i; fin_cases i <;> assumption
  · exact fun h => ⟨h 0,h 1,h 2⟩
def pos (t : T Pin) : F Pin := .neg (.le t .zero)
def lt (t u : T Pin) : F Pin := .neg (.le u t)
theorem lt_spec (t u : T Pin) (x : env) : (lt t u).int x=true ↔ t.int x<u.int x := by simp [lt,F.int]
def remTest (i : Fin 3) (expr : T Pin) : F Pin :=
  let z := v (.after i)
  .both (.le .zero z) (.both (.either (lt z d) (lt z (.neg d)))
    (CubicGateFormulas.eq expr (.add z (.mul d (v (.quotient i))))))
def Rem (m a r q : ℤ) := 0≤r ∧ (r< m ∨ r< -m) ∧ a=r+m*q
theorem remTest_spec (i : Fin 3) (expr : T Pin) (x : env) :
    (remTest i expr).int x=true ↔ Rem (mat x).det (expr.int x) (x (.after i)) (x (.quotient i)) := by
  simp only [remTest,F.int,Bool.and_eq_true,Bool.or_eq_true,eq_int,lt_spec,T.int,decide_eq_true_eq,det_spec,v,Rem]

def normP : P Pin := order (v .a) (v .b) (v .c)
def oldP (first : Bool) : P Pin := if first then normP else dense cubics (fun i => v (.old i))
def current : P Pin := dense cubics (fun i => v (.coeff i))
def qs (i : Fin 3) : P Pin := dense quadratics (fun j => v (.quad i j))
def outs (i : Fin 3) : P Pin := dense linears (fun j => v (.output i j))
def seedT (i : Fin 3) : T Pin := ![T.one,T.zero,T.zero] i
def initF : F Pin := all3 fun i => remTest i (seedT i)
def stepF (first : Bool) : F Pin := .both (identity (sub qs current) (.mul (oldP first) (oldP first)))
    (all3 fun i => remTest i (atVec (fun j => v (.here j)) (qs i)))
def finalF (first : Bool) : F Pin :=
  .both (CubicGateFormulas.eq (atVec seedT normP) .one) (.both (pos (v .claimed)) (.both (.le (v .claimed) (v .ceiling))
    (.both (identity (sub outs normP) (.mul (.coeff (v .claimed)) (oldP first)))
      (all3 fun i => CubicGateFormulas.eq (atVec (fun j => v (.here j)) (outs i))
        (.add (v (.offset i)) (.add (.mul (v (.matrix i 0)) (v (.lift 0))) (.add (.mul (v (.matrix i 1)) (v (.lift 1))) (.mul (v (.matrix i 2)) (v (.lift 2))))))))))

def N (x : env) := orderNorm (x .a) (x .b) (x .c)
def prev (first : Bool) (x : env) := if first then N x else form cubics (fun i => x (.old i))
def curr (x : env) := form cubics (fun i => x (.coeff i))
def Q (x : env) : Map3 := fun i => form quadratics (fun j => x (.quad i j))
def O (x : env) : Map3 := fun i => form linears (fun j => x (.output i j))
theorem leaf_spec (x : env) (first : Bool) : inst x (oldP first)=prev first x ∧ inst x current=curr x ∧
    (∀ i,inst x (qs i)=Q x i) ∧ (∀ i,inst x (outs i)=O x i) ∧ inst x normP=N x ∧ (∀ i,(seedT i).int x=seed i) := by
  refine ⟨?_,dense_spec ..,fun _ => dense_spec ..,fun _ => dense_spec ..,order_spec ..,?_⟩
  · cases first <;> simp [oldP,prev,normP,dense_spec,order_spec,N,v,T.int]
  · intro i; fin_cases i <;> rfl
theorem initial (x : env) : initF.int x=true ↔ ∀ i,Rem (mat x).det (seed i) (x (.after i)) (x (.quotient i)) := by
  simp only [initF,all3_spec,remTest_spec,(leaf_spec x true).2.2.2.2.2]
theorem step (first : Bool) (x : env) : (stepF first).int x=true ↔
    ((curr x).sub (Q x)).equal (.mul (prev first x) (prev first x))=true ∧
      ∀ i,Rem (mat x).det (Q x i |>.val (fun j => x (.here j))) (x (.after i)) (x (.quotient i)) := by
  obtain ⟨a,b,c,_,_,_⟩ := leaf_spec x first
  simp only [stepF,F.int,Bool.and_eq_true,identity_spec,sub_spec,all3_spec,remTest_spec,atVec_spec,inst,a,b,c,v,T.int]
theorem last (first : Bool) (x : env) : (finalF first).int x=true ↔
    (N x).val seed=1 ∧ 0<x .claimed ∧ x .claimed≤x .ceiling ∧
    ((N x).sub (O x)).equal (.mul (.c (x .claimed)) (prev first x))=true ∧
    applyMap (O x) (fun j => x (.here j))=(fun i => x (.offset i))+(mat x).mulVec (fun i => x (.lift i)) := by
  obtain ⟨a,_,_,o,n,s⟩ := leaf_spec x first
  simp only [finalF,F.int,Bool.and_eq_true,eq_int,identity_spec,sub_spec,all3_spec,atVec_spec,inst,a,o,n,s,
    v,T.int,decide_eq_true_eq,pos,Bool.not_eq_true',decide_eq_false_iff_not,not_le]
  simp only [funext_iff,applyMap,Pi.add_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three,mat,add_assoc]
end CubicNormGates
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let claims : List Name := [`CubicGateArithmetic.full_spec,
    `CubicGateArithmetic.plus_spec,
    `CubicGateArithmetic.mask_spec,
    `CubicGateArithmetic.product_spec,
    `CubicGateArithmetic.leq_spec,
    `CubicSignedGates.add_spec,
    `CubicSignedGates.mul_spec,
    `CubicSignedGates.le_spec,
    `CubicSignedGates.binary_spec,
    `CubicSignedGates.encode_spec,
    `CubicGateFormulas.arithmetic,
    `CubicGateFormulas.formula,
    `CubicGateFormulas.eq_int,
    `CubicGateFormulas.all_int,
    `CubicSymbolicChecks.atVec_spec,
    `CubicSymbolicChecks.sub_spec,
    `CubicSymbolicChecks.prod_spec,
    `CubicSymbolicChecks.expansion_spec,
    `CubicSymbolicChecks.obs_spec,
    `CubicSymbolicChecks.identity_spec,
    `CubicSymbolicChecks.power_spec,
    `CubicSymbolicChecks.dense_spec,
    `CubicSymbolicChecks.order_spec,
    `CubicModAgreement.cert,
    `CubicModAgreement.canonical,
    `CubicNormGates.det_spec,
    `CubicNormGates.all3_spec,
    `CubicNormGates.lt_spec,
    `CubicNormGates.remTest_spec,
    `CubicNormGates.leaf_spec,
    `CubicNormGates.initial,
    `CubicNormGates.step,
    `CubicNormGates.last]
  for k in claims do
    unless env.contains k do throwError "missing declaration {k}"
  let (_, result) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
