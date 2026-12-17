import CubicBooleanChecks

namespace CubicRationalBitChecks
open CubicSignedGates CubicGateArithmetic CubicGateFormulas CubicPolyhedra
variable {n : ℕ}
abbrev Frac := ZWord × ZWord
abbrev Term (n : ℕ) := Frac × Monomial n
def rationalValue (p : Frac) : ℚ := (val p.1:ℚ)/(val p.2:ℚ)
def valid (p : Frac) := 0<val p.2
def bounded (p : Frac) (B : ℕ) := width p.1≤B ∧ width p.2≤B
def input (l : List (Term n)) : Objective n := l.map fun t => (rationalValue t.1,t.2)
def point (x : Fin n → ZWord) : Point n := fun i => val (x i)
def slots (x : Fin n → ZWord) (t : Term n) : Fin 4 → ZWord :=
  match t.2 with
  | .constant => ![t.1.1,t.1.1,t.1.1,t.1.1]
  | .linear i => ![t.1.1,x i,x i,x i]
  | .quadratic i j => ![t.1.1,x i,x j,x j]
  | .cubic i j k => ![t.1.1,x i,x j,x k]
def expression : Monomial n → T (Fin 4)
  | .constant => .input 0 | .linear _ => .mul (.input 0) (.input 1)
  | .quadratic .. => .mul (.mul (.input 0) (.input 1)) (.input 2)
  | .cubic .. => .mul (.mul (.mul (.input 0) (.input 1)) (.input 2)) (.input 3)
def numerator (x : Fin n → ZWord) (t : Term n) := (expression t.2).bits (slots x t)
theorem numerator_spec (x : Fin n → ZWord) (t : Term n) (B : ℕ) (hx : ∀ i,width (x i)≤B) (h : bounded t.1 B) :
    ((val (numerator x t).1:ℤ):ℚ)=(val t.1.1:ℚ)*t.2.eval (point x) ∧
    width (numerator x t).1≤232*(B+1) ∧ (numerator x t).2≤1000000*(B+1)^2 := by
  have vars (i : Fin 4) : width (slots x t i)≤B := by
    obtain ⟨p,m⟩ := t; cases m <;> fin_cases i <;> first | exact h.1 | exact hx _
  have H := arithmetic (expression t.2) (slots x t) B vars
  have sz : (expression t.2).size≤232 := by cases t.2 <;> norm_num [expression,T.size,T.work]
  have co : (expression t.2).work≤1000000 := by cases t.2 <;> norm_num [expression,T.size,T.work]
  refine ⟨?_,H.2.1.trans (Nat.mul_le_mul_right _ sz),H.2.2.trans (Nat.mul_le_mul_right _ co)⟩
  change ((val ((expression t.2).bits (slots x t)).1:ℤ):ℚ)=_
  rw [H.1]; obtain ⟨p,m⟩ := t; cases m <;> simp [expression,T.int,slots,point,Monomial.eval,mul_assoc]

theorem product_width (x y : ZWord) : width (CubicSignedGates.mul x y).1≤2*width x+width y+1 := by
  have hp := plus_spec (product x.1 y.1).1 (product x.2 y.2).1 false
  have hn := plus_spec (product x.1 y.2).1 (product x.2 y.1).1 false
  simp only [CubicSignedGates.mul,width,hp.2.1,hn.2.1]
  have a := (product_spec x.1 y.1).2.1; have b := (product_spec x.2 y.2).2.1
  have c := (product_spec x.1 y.2).2.1; have d := (product_spec x.2 y.1).2.1
  omega

def join (a q : ZWord) (z : Frac) : Count Frac :=
  let x := CubicSignedGates.mul q z.1; let y := CubicSignedGates.mul a z.2
  let u := CubicSignedGates.add x.1 y.1; let v := CubicSignedGates.mul q z.2
  ((u.1,v.1),x.2+y.2+u.2+v.2)

theorem join_spec (a q : ZWord) (z : Frac) (M W K : ℕ) (ha : width a≤M) (hq : width q≤M)
    (hz : bounded z W) (m : M≤K) (w : W≤K) :
    val (join a q z).1.1=val q*val z.1+val a*val z.2 ∧ val (join a q z).1.2=val q*val z.2 ∧
    bounded (join a q z).1 (W+2*M+2) ∧ (join a q z).2≤500*(K+1)^2 := by
  obtain ⟨u,ub,uc⟩ := mul_spec q z.1 K (hq.trans m) (hz.1.trans w)
  obtain ⟨v,vb,vc⟩ := mul_spec a z.2 K (ha.trans m) (hz.2.trans w)
  obtain ⟨d,db,dc⟩ := mul_spec q z.2 K (hq.trans m) (hz.2.trans w)
  have A := add_spec (CubicSignedGates.mul q z.1).1 (CubicSignedGates.mul a z.2).1
  have ub' := product_width q z.1; have vb' := product_width a z.2; have db' := product_width q z.2
  have ⟨h1,h2⟩ := hz
  refine ⟨A.1.trans (by rw [u,v]),d,⟨A.2.1.trans (by omega),by change width (CubicSignedGates.mul q z.2).1≤_; omega⟩,?_⟩
  change _+_+_+_≤_
  have top : max (width (CubicSignedGates.mul q z.1).1) (width (CubicSignedGates.mul a z.2).1)≤3*K+1 := max_le ub vb
  have hcost := A.2.2.trans (Nat.mul_le_mul_left 10 top)
  nlinarith only [uc,vc,dc,hcost,Nat.zero_le (K*K),Nat.zero_le K]

def base : Frac := (([],[]),([true],[]))
def accumulate (x : Fin n → ZWord) : List (Term n) → Count Frac
  | [] => (base,0)
  | t::ts =>
    let z := accumulate x ts; let a := numerator x t; let k := join a.1 t.1.2 z.1
    (k.1,z.2+a.2+k.2)
def words (m B : ℕ) := (m+1)*(500*(B+1))
def budget (m B : ℕ) := m*(1001000*(words m B+1)^2)
theorem accumulate_spec (x : Fin n → ZWord) (ts : List (Term n)) (B : ℕ) (hx : ∀ i,width (x i)≤B)
    (ht : ∀ t∈ts,valid t.1 ∧ bounded t.1 B) :
    valid (accumulate x ts).1 ∧ ((val (accumulate x ts).1.1:ℤ):ℚ)=
      (val (accumulate x ts).1.2:ℚ)*evaluate (input ts) (point x) ∧
    bounded (accumulate x ts).1 (words ts.length B) ∧ (accumulate x ts).2≤budget ts.length B := by
  induction ts with
  | nil => simp [accumulate,base,valid,val,value,bit,input,evaluate,bounded,width,words,budget] <;> omega
  | cons t ts ih =>
    obtain ⟨tp,h⟩ := ht _ List.mem_cons_self
    obtain ⟨rp,re,rb,rc⟩ := ih (fun a ha => ht _ (List.mem_cons_of_mem _ ha))
    obtain ⟨te,tb,tc⟩ := numerator_spec x t B hx h
    let W := words ts.length B; let K := words (ts.length+1) B
    have jump : K=W+500*(B+1) := by dsimp [W,K,words]; ring
    have rise : W≤K := by omega
    have cap : 232*(B+1)≤K := by omega
    obtain ⟨ne,de,wb,cost⟩ := join_spec (numerator x t).1 t.1.2 (accumulate x ts).1 (232*(B+1)) W K tb
      (h.2.trans (by omega)) rb cap rise
    let z := (accumulate x ts).1
    have dq : 0<val t.1.2 := tp; have dz : 0<val z.2 := rp
    refine ⟨?_,?_,⟨wb.1.trans (by change _≤K; omega),wb.2.trans (by change _≤K; omega)⟩,?_⟩
    · change 0<val (join _ _ _).1.2; rw [de]; exact mul_pos dq dz
    · change ((val (join _ _ _).1.1:ℤ):ℚ)= (val (join _ _ _).1.2:ℚ)*(rationalValue t.1*t.2.eval (point x)+evaluate (input ts) (point x))
      rw [ne,de]; push_cast; rw [re,te]; unfold rationalValue
      field_simp [show (val t.1.2:ℚ)≠0 by exact_mod_cast dq.ne']; ring
    · have sq := Nat.pow_le_pow_left (Nat.succ_le_succ rise) 2
      have old := rc.trans (Nat.mul_le_mul_left ts.length (Nat.mul_le_mul_left 1001000 sq))
      have bigger := tc.trans (Nat.mul_le_mul_left 1000000 (Nat.pow_le_pow_left (show B+1≤K+1 by omega) 2))
      change (accumulate x ts).2+(numerator x t).2+(join _ _ _).2≤(ts.length+1)*(1001000*(K+1)^2)
      change (accumulate x ts).2≤ts.length*(1001000*(K+1)^2) at old
      rw [add_mul,one_mul]; omega

def test (x : Fin n → ZWord) (ts : List (Term n)) : Count Bool :=
  let z := accumulate x ts; let h := CubicSignedGates.le z.1.1 ([],[]); (h.1,z.2+h.2)
theorem test_spec (x : Fin n → ZWord) (ts : List (Term n)) (B : ℕ) (hx : ∀ i,width (x i)≤B)
    (ht : ∀ t∈ts,valid t.1 ∧ bounded t.1 B) :
    ((test x ts).1=true ↔ evaluate (input ts) (point x)≤0) ∧
    (test x ts).2≤budget ts.length B+14*words ts.length B+5 := by
  obtain ⟨pos,eq,w,c⟩ := accumulate_spec x ts B hx ht
  have A := le_spec (accumulate x ts).1.1 ([],[])
  have D : (0:ℚ)<val (accumulate x ts).1.2 := by exact_mod_cast (show (0:ℤ)<_ from pos)
  refine ⟨A.1.trans ?_,?_⟩
  · change val _≤0 ↔ _
    rw [← Int.cast_nonpos (R:=ℚ),eq]; constructor
    · intro h; by_contra! pos'; exact (not_lt_of_ge h) (mul_pos D pos')
    · exact mul_nonpos_of_nonneg_of_nonpos D.le
  · have H := A.2
    simp only [show width ([],[])=0 from rfl,Nat.max_zero] at H
    change _+_≤_; have K := Nat.mul_le_mul_left 14 w.1; omega
end CubicRationalBitChecks

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicRationalBitChecks.numerator_spec,
    `CubicRationalBitChecks.product_width,
    `CubicRationalBitChecks.join_spec,
    `CubicRationalBitChecks.accumulate_spec,
    `CubicRationalBitChecks.test_spec]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
