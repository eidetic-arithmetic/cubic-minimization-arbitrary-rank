import CubicNormIdentitySamples
import CubicRawWitnessBudget

namespace CubicSampleGates
open CubicGateArithmetic CubicSignedGates CubicGateFormulas CubicSymbolicChecks
open CubicRawBitInput CubicRationalBitChecks CubicPolyhedra CubicNormCertificates CubicCertificateLattice
open CubicDenseCertificates CubicNormIdentitySamples
open scoped Matrix
set_option maxRecDepth 1500
set_option pp.maxSteps 600

inductive AxisPin where | origin | col (i : Fin 3) | arg (i : Fin 3)
def affine : T AxisPin := .add (.input .origin) (.add (.mul (.input (.col 0)) (.input (.arg 0)))
  (.add (.mul (.input (.col 1)) (.input (.arg 1))) (.mul (.input (.col 2)) (.input (.arg 2)))))
def lineEnv (p : ZWord) (v y : Fin 3 → ZWord) : AxisPin → ZWord
  | .origin => p | .col i => v i | .arg i => y i

def image {n} (p : Fin n → ZWord) (M : Fin n → Fin 3 → ZWord) (y : Fin 3 → ZWord) :
    Count (Fin n → ZWord) :=
  (fun i => (affine.bits (lineEnv (p i) (M i) y)).1,∑ i,(affine.bits (lineEnv (p i) (M i) y)).2)

theorem image_spec {n} (p : Fin n → ZWord) (M : Fin n → Fin 3 → ZWord) (y : Fin 3 → ZWord) (w : ℕ)
    (hp : ∀ i,width (p i)≤w) (hm : ∀ i j,width (M i j)≤w) (hy : ∀ i,width (y i)≤w) :
    let X := image p M y
    point X.1=(val ∘ p)+Matrix.mulVec ((fun i j => val (M i j)) : Matrix (Fin n) (Fin 3) ℤ) (val ∘ y) ∧
    (∀ i,width (X.1 i)≤affine.size*(w+1)) ∧ X.2≤n*(affine.work*(w+1)^2) := by
  have spec (i) := arithmetic affine (lineEnv (p i) (M i) y) w (fun j => by cases j <;> first | apply hp | apply hm | apply hy)
  refine ⟨?_,fun i => (spec i).2.1,?_⟩
  · funext i
    change val (affine.bits (lineEnv (p i) (M i) y)).1=_
    rw [(spec i).1]; simp [affine,T.int,lineEnv,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Function.comp_def]; ring
  · exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (spec i).2.2)).trans_eq (by simp)

theorem raw_denominator {n} (x : Fin n → ZWord) (w : ℕ) (ts : Objective n) (ht : ∀ t∈ts,fits w t.1) :
    val (accumulate x (polynomial w ts)).1.2=(CubicClearInput.denom ts:ℤ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have base := ih (fun t ht' => ht t (List.mem_cons_of_mem _ ht'))
    let a := (field w t.1).2
    let b := (accumulate x (polynomial w ts)).1.2
    have ma := mul_spec a b (max (width a) (width b)) (le_max_left ..) (le_max_right ..)
    have va : val a=t.1.den := (encode_spec w _ (by simpa using (ht t List.mem_cons_self).2)).1
    change val (CubicSignedGates.mul a b).1=_
    rw [ma.1,va]; dsimp only [b]; rw [base]; simp [CubicClearInput.denom]

theorem raw_numerator {n} (f : Objective n) (w V : ℕ) (x : Fin n → ZWord)
    (hf : ∀ t∈f,fits w t.1) (hw : w≤V) (hx : ∀ i,width (x i)≤V) :
    let z := accumulate x (polynomial w f)
    (val z.1.1:ℚ)=CubicClearInput.denom f*evaluate f (point x) ∧
    width z.1.1≤words f.length V ∧ z.2≤budget f.length V := by
  have terms : ∀ t∈polynomial w f,valid t.1 ∧ bounded t.1 V := by
    intro t h; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,hp,hb⟩ := field_spec w s.1 (hf s hs)
    exact ⟨hp,hb.1.trans hw,hb.2.trans hw⟩
  obtain ⟨_,eq,bnd,work⟩ := accumulate_spec x (polynomial w f) V hx terms
  rw [raw_denominator x w f hf,polynomial_spec f w hf] at eq
  simpa only [CubicRawBitInput.polynomial,List.length_map,Int.cast_natCast] using And.intro eq (And.intro bnd.1 work)

inductive Tag where | a | b | c | gain | bias | scale | score | z (i : Fin 3)
def compareF : F Tag :=
  CubicGateFormulas.eq (.mul (.input .scale) (.input .score))
    (.add (.mul (.input .gain) (atVec (fun i => .input (.z i)) (order (.input .a) (.input .b) (.input .c)))) (.input .bias))
def compareEnv (a b c gain bias d num : ZWord) (z : Fin 3 → ZWord) : Tag → ZWord
  | .a => a | .b => b | .c => c | .gain => gain | .bias => bias | .scale => d | .score => num | .z i => z i

theorem compare_spec (a b c gain bias d num : ZWord) (z : Fin 3 → ZWord) (w : ℕ)
    (hf : ∀ i,width (compareEnv a b c gain bias d num z i)≤w) :
    let k := compareF.bits (compareEnv a b c gain bias d num z)
    (k.1=true ↔ val d*val num=val gain*(orderNorm (val a) (val b) (val c)).val (val ∘ z)+val bias) ∧
    k.2≤compareF.work*(w+1)^2 := by
  obtain ⟨eq,work⟩ := formula compareF _ w hf
  refine ⟨?_,work⟩
  rw [eq,compareF,eq_int]; simp only [T.int,compareEnv,atVec_spec,order_spec]; rfl

def sampleBudget (n m w : ℕ) :=
  let V := affine.size*(w+1)+w
  let K := words m V+V
  (n+3)*(affine.work*(w+1)^2)+budget m V+compareF.work*(K+1)^2

def one {n} (f : List (Term n)) (p : Fin n → ZWord) (M : Fin n → Fin 3 → ZWord)
    (o : Fin 3 → ZWord) (A : Fin 3 → Fin 3 → ZWord) (a b c gain bias d : ZWord) (y : Fin 3 → ZWord) : Count Bool :=
  let x := image p M y; let z := image o A y
  let v := accumulate x.1 f; let t := compareF.bits (compareEnv a b c gain bias d v.1.1 z.1)
  (t.1,x.2+z.2+v.2+t.2)

theorem one_spec {n} (f : Objective n) (w : ℕ) (p : Fin n → ZWord) (M : Fin n → Fin 3 → ZWord)
    (o : Fin 3 → ZWord) (A : Fin 3 → Fin 3 → ZWord) (a b c gain bias d : ZWord) (y : Fin 3 → ZWord)
    (hp : ∀ i,width (p i)≤w) (hm : ∀ i j,width (M i j)≤w) (ho : ∀ i,width (o i)≤w)
    (hA : ∀ i j,width (A i j)≤w) (hy : ∀ i,width (y i)≤w)
    (hdata : ∀ j,width (compareEnv a b c gain bias d d o j)≤w)
    (hf : ∀ t∈f,fits w t.1) :
    let t := one (polynomial w f) p M o A a b c gain bias d y
    let X := (val ∘ p)+Matrix.mulVec ((fun i j => val (M i j)) : Matrix (Fin n) (Fin 3) ℤ) (val ∘ y)
    let Z := (val ∘ o)+Matrix.mulVec ((fun i j => val (A i j)) : Mat) (val ∘ y)
    (t.1=true ↔ (val d:ℚ)*CubicClearInput.denom f*evaluate f X =
      (val gain:ℚ)*((orderNorm (val a) (val b) (val c)).val Z:ℚ)+val bias) ∧
    t.2≤sampleBudget n f.length w := by
  let V := affine.size*(w+1)+w
  let K := words f.length V+V
  let x := image p M y; let z := image o A y; let num := accumulate x.1 (polynomial w f)
  obtain ⟨xe,xb,xc⟩ := image_spec p M y w hp hm hy
  obtain ⟨ze,zb,zc⟩ := image_spec o A y w ho hA hy
  have vw : w≤V := Nat.le_add_left ..; have av : affine.size*(w+1)≤V := Nat.le_add_right ..
  have vk : V≤K := Nat.le_add_left ..
  obtain ⟨ne,nb,nc⟩ := raw_numerator f w V x.1 hf vw (fun i => (xb i).trans av)
  have bound (j) : width (compareEnv a b c gain bias d num.1.1 z.1 j)≤K := by
    cases j with
    | score => exact nb.trans (Nat.le_add_right ..)
    | z i => exact ((zb i).trans av).trans vk
    | a => exact ((hdata .a).trans vw).trans vk
    | b => exact ((hdata .b).trans vw).trans vk
    | c => exact ((hdata .c).trans vw).trans vk
    | gain => exact ((hdata .gain).trans vw).trans vk
    | bias => exact ((hdata .bias).trans vw).trans vk
    | scale => exact ((hdata .scale).trans vw).trans vk
  obtain ⟨pass,pc⟩ := compare_spec a b c gain bias d num.1.1 z.1 K bound
  refine ⟨?_,?_⟩
  · change ((compareF.bits (compareEnv a b c gain bias d num.1.1 z.1)).1=true ↔ _)
    rw [pass]
    change val ∘ z.1=_ at ze
    rw [ze]
    rw [←xe]; rw [mul_assoc,←ne]
    exact_mod_cast Iff.rfl
  · change x.2+z.2+num.2+_≤_
    unfold sampleBudget; rw [add_mul]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add xc zc) nc) pc

def meet : List (Count Bool) → Count Bool
  | [] => (true,0)
  | p::ps => let t := meet ps; (p.1 && t.1,p.2+t.2+1)

theorem meet_spec {α} (l : List α) (f : α → Count Bool) (C : ℕ) (h : ∀ i∈l,(f i).2≤C) :
    ((meet (l.map f)).1=true ↔ ∀ i∈l,(f i).1=true) ∧ (meet (l.map f)).2≤l.length*(C+1) := by
  induction l with
  | nil => simp [meet]
  | cons a as ih =>
    obtain ⟨eq,cs⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have ch := h a List.mem_cons_self
    refine ⟨?_,?_⟩
    · simp only [List.map_cons,meet,Bool.and_eq_true,eq,List.forall_mem_cons]
    · change (f a).2+(meet (as.map f)).2+1≤(as.length+1)*(C+1)
      rw [Nat.add_mul,one_mul]; omega

def nodes : List (Fin 3 → Fin 4) := (List.finRange 4).flatMap fun a =>
  (List.finRange 4).flatMap fun b => (List.finRange 4).map fun c => ![a,b,c]

theorem coverage (q : Fin 3 → Fin 4) : q∈nodes := by
  have e : ![q 0,q 1,q 2]=q := by funext j; fin_cases j <;> rfl
  simp only [nodes,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and]
  exact ⟨q 0,q 1,q 2,e⟩

theorem count : nodes.length=64 := by decide

def verifier {n} (f : List (Term n)) (p : Fin n → ZWord) (M : Fin n → Fin 3 → ZWord)
    (o : Fin 3 → ZWord) (A : Fin 3 → Fin 3 → ZWord) (a b c gain bias d : ZWord) : Count Bool :=
  meet (nodes.map (fun q => one f p M o A a b c gain bias d (fun i => encode 2 (sample q i))))

theorem identity {n} (f : Objective n) (w : ℕ) (two : 2≤w) (p : Fin n → ZWord) (M : Fin n → Fin 3 → ZWord)
    (o : Fin 3 → ZWord) (A : Fin 3 → Fin 3 → ZWord) (a b c gain bias d : ZWord)
    (hp : ∀ i,width (p i)≤w) (hm : ∀ i j,width (M i j)≤w) (ho : ∀ i,width (o i)≤w)
    (hA : ∀ i j,width (A i j)≤w) (hdata : ∀ j,width (compareEnv a b c gain bias d d o j)≤w)
    (hf : ∀ t∈f,fits w t.1) :
    let z := verifier (polynomial w f) p M o A a b c gain bias d
    z.1=CubicNormPolyhedron.identityTest f (val ∘ p) (fun i j => val (M i j)) (val a) (val b) (val c)
      (fun i j => val (A i j)) (val ∘ o) (val d) (val gain) (val bias) ∧
    z.2≤64*(sampleBudget n f.length w+1) := by
  let F := fun q => one (polynomial w f) p M o A a b c gain bias d (fun i => encode 2 (sample q i))
  have spec (q : Fin 3 → Fin 4) (i) := encode_spec 2 (sample q i) (show (sample q i).natAbs<2^2 by
    simpa only [sample,Int.natAbs_ofNat] using (q i).isLt)
  have eq (q : Fin 3 → Fin 4) : val ∘ (fun i => encode 2 (sample q i))=sample q := funext fun i => (spec q i).1
  have row (q : Fin 3 → Fin 4) := one_spec f w p M o A a b c gain bias d (fun i => encode 2 (sample q i))
    hp hm ho hA (fun i => (spec q i).2.le.trans two) hdata hf
  obtain ⟨ok,work⟩ := meet_spec nodes F (sampleBudget n f.length w) (fun q _ => (row q).2)
  change (meet (nodes.map F)).1=_ ∧ _
  refine ⟨?_,by simpa only [verifier,count] using work⟩
  rw [← CubicNormIdentitySamples.check_iff]
  apply Bool.eq_iff_iff.mpr
  rw [ok,CubicNormIdentitySamples.check,decide_eq_true_eq]
  constructor
  · intro h q; have pass := (row q).1.mp (h q (coverage q)); rw [eq q] at pass; exact pass
  · intro h q _; apply (row q).1.mpr; rw [eq q]; exact h q

end CubicSampleGates
