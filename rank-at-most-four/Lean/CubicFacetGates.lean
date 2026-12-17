import CubicSampleGates
import CubicFacetSamples
import CubicFieldGuardGates

namespace CubicFacetGates
open CubicGateArithmetic CubicSignedGates CubicGateFormulas CubicSymbolicChecks
open CubicFacetSamples CubicSampleGates CubicRawBitInput CubicRationalBitChecks CubicBitThreshold
open CubicPolyhedra CubicNormCertificates CubicCertificateLattice CubicDenseCertificates
open CubicNormPolyhedron CubicOrderBalance RationalProjection
open scoped Matrix
set_option maxHeartbeats 700000
set_option pp.maxSteps 700
variable {n : ℕ}

structure Data (α : Type) where
  s : α
  b : α
  m : Fin 3 → α
def Data.row (v : Data ZWord) : Row := ⟨val v.s,val ∘ v.m,val v.b⟩
def Data.bounded (v : Data ZWord) (w : ℕ) := width v.s≤w ∧ width v.b≤w ∧ ∀ i,width (v.m i)≤w

inductive FPin where | a | b | c | s | rhs | m (i : Fin 3)
private abbrev v (i : FPin) := T.input i
private def lin : Fin 3 → T FPin :=
  ![T.add (v (.m 2)) (.neg (.add (.mul (v .c) (v (.m 1))) (.mul (v .b) (v (.m 0))))),
    T.add (v (.m 1)) (.neg (.mul (v .c) (v (.m 0)))),v (.m 0)]
private def face : F FPin :=
  let N := atVec lin (order (v .a) (v .b) (v .c))
  .both (.neg (.le (v .s) .zero)) (.either (.neg (.le .zero N))
    (.both (CubicGateFormulas.eq (v (.m 0)) .zero) (.both (CubicGateFormulas.eq (v (.m 1)) .zero)
    (.both (CubicGateFormulas.eq (v (.m 2)) .zero) (.le .zero (v .rhs))))))
private def fenv {α} (a b c : α) (g : Data α) : FPin → α
  | .a => a | .b => b | .c => c | .s => g.s | .rhs => g.b | .m i => g.m i

private theorem lin_gap (b c : ℤ) (g : Vec) :
    normalElement b c (rational g)= ![g 2-(c*g 1+b*g 0),g 1-c*g 0,g 0] := by
  have eq : OneRecessionDirection.integral (rational g)=g := by
    funext i
    have k := OneRecessionDirection.integral_eq (rational g) i
    simpa [rational,OneRecessionDirection.denominator] using k
  rw [normalElement,eq]; simp only [sub_sub]

private theorem face_sem (a b c : ℤ) (g : Data ℤ) :
    face.int (fenv a b c g)=true ↔ 0<g.s ∧ rowTest a b c (⟨rational g.m,g.b⟩)=true := by
  let e := fenv a b c g
  have E : (fun i => (lin i).int e)=normalElement b c (rational g.m) := by
    rw [lin_gap b c]; funext i; fin_cases i <;> simp [lin,T.int,e,v,fenv] <;> ring
  have zn : rational g.m=0 ↔ g.m 0=0 ∧ g.m 1=0 ∧ g.m 2=0 := by
    constructor
    · intro h
      have z (i) : g.m i=0 := by exact_mod_cast (show (g.m i:ℚ)=0 from congrFun h i)
      exact ⟨z 0,z 1,z 2⟩
    · rintro ⟨h,k,l⟩; funext i; fin_cases i <;> simp [rational,h,k,l]
  change face.int e=true ↔ _
  simp only [face,F.int,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    not_le,atVec_spec,order_spec,E,eq_int,T.int,v,e,fenv,rowTest,decide_eq_true_eq,zn,Int.cast_nonneg]
  tauto

def faceGate (a b c : ZWord) (g : Data ZWord) := face.bits (fenv a b c g)
def faceWork := face.work
theorem face_spec (a b c : ZWord) (g : Data ZWord) (w : ℕ)
    (ha : width a≤w) (hb : width b≤w) (hc : width c≤w) (hg : g.bounded w) :
    ((faceGate a b c g).1=true ↔ 0<g.row.scale ∧ rowTest (val a) (val b) (val c) g.row.inequality=true) ∧
    (faceGate a b c g).2≤faceWork*(w+1)^2 := by
  obtain ⟨e,k⟩ := formula face (fenv a b c g) w (fun i => by cases i <;> first | exact ha | exact hb | exact hc | exact hg.1 | exact hg.2.1 | apply hg.2.2)
  have env : (fun j => val (fenv a b c g j))=fenv (val a) (val b) (val c) ⟨val g.s,val g.b,val ∘ g.m⟩ := by funext i; cases i <;> rfl
  exact ⟨by rw [show (faceGate a b c g).1=_ from e,env]; exact face_sem ..,k⟩

inductive RPin where | s | rhs | m (i : Fin 3) | z (i : Fin 3) | num | den
private abbrev t (i : RPin) := T.input i
private def evalGap : T RPin := .add (.neg (t .rhs)) (.add (.mul (t (.m 0)) (t (.z 0)))
  (.add (.mul (t (.m 1)) (t (.z 1))) (.mul (t (.m 2)) (t (.z 2)))))
private def equality : F RPin := CubicGateFormulas.eq (.mul (t .s) (t .num)) (.mul evalGap (t .den))
private def renv (g : Data ZWord) (z : Fin 3 → ZWord) (f : Frac) : RPin → ZWord
  | .s => g.s | .rhs => g.b | .m i => g.m i | .z i => z i | .num => f.1 | .den => f.2
private theorem gap_values (r : RowCode n) (x : Point n) : evaluate (input (terms r)) x=gap (inequality r) (rational x) := by
  rw [terms,shift_value]
  simp only [input,evaluate,List.map_ofFn,List.sum_ofFn,Monomial.eval,gap,dot,rational,inequality,Function.comp_apply]; ring

private theorem equality_spec (g : Data ZWord) (z : Fin 3 → ZWord) (f : Frac) (H : ℚ) (den : valid f)
    (eq : (val f.1:ℚ)=(val f.2:ℚ)*H) :
    equality.int (val ∘ renv g z f)=true ↔ (g.row.scale:ℚ)*H=gap g.row.inequality (rational (point z)) := by
  rw [equality,eq_int]
  let Z : ℤ := -val g.b+(val (g.m 0)*val (z 0)+(val (g.m 1)*val (z 1)+val (g.m 2)*val (z 2)))
  have k : gap g.row.inequality (rational (point z))=(Z:ℚ) := by
    simp [Z,gap,Row.inequality,Data.row,rational,point,dot,Fin.sum_univ_three]; ring
  rw [k]; change val g.s*val f.1=Z*val f.2 ↔ (val g.s:ℚ)*H=(Z:ℚ)
  have pos : (0:ℚ)<val f.2 := by exact_mod_cast den
  calc
    _ ↔ (val g.s:ℚ)*(val f.1:ℚ)=(Z:ℚ)*val f.2 := by exact_mod_cast Iff.rfl
    _ ↔ _ := by rw [eq,mul_left_comm,mul_comm (Z:ℚ),mul_right_inj' pos.ne']

def atNode (r : RowCode n) (g : Data ZWord) (p : Fin n → ZWord) (M : Fin n → Fin 3 → ZWord)
    (o : Fin 3 → ZWord) (A : Fin 3 → Fin 3 → ZWord) (i : Fin 4) : Count Bool :=
  let y := fun j => encode 1 (node i j)
  let x := image p M y; let z := image o A y
  let v := accumulate x.1 (terms r); let k := equality.bits (renv g z.1 v.1)
  (k.1,x.2+z.2+v.2+k.2)
def nodeBudget (n w : ℕ) :=
  let V := CubicSampleGates.affine.size*(w+1)+w; let K := words (n+1) V+V
  (n+3)*(CubicSampleGates.affine.work*(w+1)^2)+budget (n+1) V+equality.work*(K+1)^2

private theorem bit_node (i : Fin 4) (j : Fin 3) : (node i j).natAbs<2^1 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [node]
  · by_cases e : k=j <;> simp [node,Pi.single_apply,e]

theorem node_spec (r : RowCode n) (g : Data ZWord) (p : Fin n → ZWord) (M : Fin n → Fin 3 → ZWord)
    (o : Fin 3 → ZWord) (A : Fin 3 → Fin 3 → ZWord) (i : Fin 4) (w : ℕ) (one : 1≤w)
    (hr : ready r w) (hg : g.bounded w) (hp : ∀ i,width (p i)≤w) (hm : ∀ i j,width (M i j)≤w)
    (ho : ∀ i,width (o i)≤w) (hA : ∀ i j,width (A i j)≤w) :
    let k := atNode r g p M o A i
    let X := (val ∘ p)+Matrix.mulVec ((fun i j => val (M i j)) : Matrix (Fin n) (Fin 3) ℤ) (node i)
    let Z := (val ∘ o)+Matrix.mulVec ((fun i j => val (A i j)) : Mat) (node i)
    (k.1=true ↔ gap g.row.inequality (rational Z)=(g.row.scale:ℚ)*gap (inequality r) (rational X)) ∧
    k.2≤nodeBudget n w := by
  let y := fun j => encode 1 (node i j)
  let x := image p M y; let z := image o A y
  let V := CubicSampleGates.affine.size*(w+1)+w; let K := words (n+1) V+V
  have vw : w≤V := Nat.le_add_left ..; have av : CubicSampleGates.affine.size*(w+1)≤V := Nat.le_add_right ..
  have vk : V≤K := Nat.le_add_left ..
  have yh (j) := encode_spec 1 _ (bit_node i j)
  have ye : val ∘ y=node i := funext (fun j => (yh j).1)
  obtain ⟨xe,xb,xc⟩ := image_spec p M y w hp hm (fun j => (yh j).2.le.trans one)
  obtain ⟨ze,zb,zc⟩ := image_spec o A y w ho hA (fun j => (yh j).2.le.trans one)
  rw [ye] at xe ze
  let num := accumulate x.1 (terms r)
  have len : (terms r).length=n+1 := by simp [terms,shifted]
  obtain ⟨pos,sem,bnd,work⟩ := accumulate_spec x.1 (terms r) V (fun j => (xb j).trans av)
    (fun t ht => by obtain ⟨a,b⟩ := row_good r w hr t ht; exact ⟨a,b.1.trans vw,b.2.trans vw⟩)
  rw [gap_values] at sem; rw [len] at bnd work
  have eb : ∀ j,width (renv g z.1 num.1 j)≤K := by
    intro j; cases j with
    | s => exact (hg.1.trans vw).trans vk
    | rhs => exact (hg.2.1.trans vw).trans vk
    | m j => exact ((hg.2.2 j).trans vw).trans vk
    | z j => exact ((zb j).trans av).trans vk
    | num => exact bnd.1.trans (Nat.le_add_right ..)
    | den => exact bnd.2.trans (Nat.le_add_right ..)
  obtain ⟨check,cost⟩ := formula equality _ K eb
  refine ⟨?_,?_⟩
  · change (equality.bits (renv g z.1 num.1)).1=true ↔ _
    rw [check]
    change equality.int (val ∘ renv g z.1 num.1)=true ↔ _
    rw [equality_spec g z.1 num.1 _ pos sem]
    change point x.1=_ at xe
    change point z.1=_ at ze
    rw [←xe,←ze]; exact eq_comm
  · change x.2+z.2+num.2+_≤_
    unfold nodeBudget; rw [add_mul]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add xc zc) work) cost

def rowBudget (n w : ℕ) := faceWork*(w+1)^2+4*(nodeBudget n w+1)+1
def verify (r : RowCode n) (g : Data ZWord) (p : Fin n → ZWord) (M : Fin n → Fin 3 → ZWord)
    (o : Fin 3 → ZWord) (A : Fin 3 → Fin 3 → ZWord) (a b c : ZWord) : Count Bool :=
  let h := faceGate a b c g
  let k := meet ((List.finRange 4).map (atNode r g p M o A))
  (h.1 && k.1,h.2+k.2+1)

attribute [local irreducible] faceGate atNode faceWork nodeBudget

theorem row_spec (r : RowCode n) (g : Data ZWord) (p : Fin n → ZWord) (M : Fin n → Fin 3 → ZWord)
    (o : Fin 3 → ZWord) (A : Fin 3 → Fin 3 → ZWord) (a b c : ZWord) (w : ℕ) (one : 1≤w)
    (hr : ready r w) (hg : g.bounded w) (hp : ∀ i,width (p i)≤w) (hm : ∀ i j,width (M i j)≤w)
    (ho : ∀ i,width (o i)≤w) (hA : ∀ i j,width (A i j)≤w) (ha : width a≤w) (hb : width b≤w) (hc : width c≤w) :
    let out := verify r g p M o A a b c
    (out.1=true ↔ Matches (inequality r) (val ∘ p) (fun i j => val (M i j)) (fun i j => val (A i j)) (val ∘ o) g.row ∧
      rowTest (val a) (val b) (val c) g.row.inequality=true) ∧ out.2≤rowBudget n w := by
  have rs (i) := node_spec r g p M o A i w one hr hg hp hm ho hA
  obtain ⟨face,fc⟩ := face_spec a b c g w ha hb hc hg
  obtain ⟨meetEq,mc⟩ := meet_spec (List.finRange 4) (atNode r g p M o A) (nodeBudget n w) (fun i _ => (rs i).2)
  simp only [List.length_finRange] at mc
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add fc mc) 1⟩
  simp only [verify,Bool.and_eq_true,face,meetEq,List.mem_finRange,forall_const,Matches,(rs _).1]
  tauto

end CubicFacetGates
