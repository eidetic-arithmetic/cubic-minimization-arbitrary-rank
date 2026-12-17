import CubicClearInput
import CubicBeyondThree

namespace CubicBoundedRadical
open CubicPolyhedra CubicIntegerJets CubicClearInput CubicRadicalKernel TernarySlices RationalProjection
open CubicDifferences CubicShortKernel CubicEssentialMinimum CubicFiberReduction IntegerLineOptimizer
variable {n : ℕ}
def lengthBound (f : Objective n) := CubicShortKernel.width n*(2*inputWidth f+9)
def ratEight (g : Point n → ℚ) (u v w : Point n) :=
  ((g (u+v+w)-g (u+v))-(g (u+w)-g u))-((g (v+w)-g v)-(g w-g 0))
theorem entry (f : Objective n) (i j k : Fin n) :
    row f i j k=ratEight (evaluate f) (axisZ i) (axisZ j) (axisZ k) := by
  have h := triple f i j (axisZ k) 0
  rw [dot_axis] at h; rw [←h]
  simp only [delta_eval,zero_add,ratEight,add_comm,add_left_comm,add_assoc]; ring
theorem scaled (f : Objective n) (i j k : Fin n) :
    (coeff (clear f) i j k:ℚ)=(denom f:ℚ)*row f i j k := by
  rw [entry]; simp only [coeff,eight,Int.cast_sub,correct_eval,evaluate_clear,ratEight]; ring

theorem agrees (f : Objective n) (v : Point n) :
    (∀ ij : Fin n × Fin n,CubicShortKernel.pair (coeff (clear f) ij.1 ij.2) v=0) ↔ InKernel f (rational v) := by
  have eq (i j : Fin n) : ((CubicShortKernel.pair (coeff (clear f) i j) v:ℤ):ℚ)=(denom f:ℚ)*dot (row f i j) (rational v) := by
    simp only [CubicShortKernel.pair,Int.cast_sum,Int.cast_mul,scaled,dot,rational,Finset.mul_sum,mul_assoc]
  have nz : (denom f:ℚ)≠0 := by exact_mod_cast (denominator_pos f).ne'
  constructor
  · intro h i j; apply (mul_eq_zero.mp _).resolve_left nz
    exact (eq i j).symm.trans (by rw [show CubicShortKernel.pair (coeff (clear f) i j) v=0 from h (i,j)]; norm_num)
  · intro h ⟨i,j⟩
    have he : ((CubicShortKernel.pair (coeff (clear f) i j) v:ℤ):ℚ)=0 := (eq i j).trans (by rw [h i j,mul_zero])
    exact_mod_cast he

theorem short_vector (f : Objective n) (rad : ∃ d : Fin n → ℚ,d≠0 ∧ InKernel f d) :
    ∃ z : Point n,z≠0 ∧ InKernel f (rational z) ∧ ∀ j,|z j|≤(2:ℤ)^lengthBound f := by
  let R (ij : Fin n × Fin n) := coeff (clear f) ij.1 ij.2
  have init : ∃ v : Point n,v≠0 ∧ ∀ ij,CubicShortKernel.pair (R ij) v=0 := by
    have cert := select_spec f
    cases he : select f with
    | none => rw [he] at cert; obtain ⟨d,nz,k⟩ := rad; exact False.elim (nz (cert d k))
    | some v =>
      rw [he] at cert; obtain ⟨⟨i,hi⟩,hv⟩ := cert
      exact ⟨v,fun e => by rw [e] at hi; exact (lt_irrefl (0:ℤ)) hi,(agrees f v).mpr hv⟩
  have ⟨len,fields⟩ := cleared_bounds f
  obtain ⟨z,nz,k,b⟩ := bounded R (2*inputWidth f+8) (fun ij j => data_bound _ _ fields len ij.1 ij.2 j) init
  exact ⟨z,nz,(agrees f z).mp k,b⟩

abbrev Grid (n w : ℕ) := Fin n → Fin (2^(w+2))
def decode {w : ℕ} (a : Grid n w) : Point n := fun j => ((a j:ℕ):ℤ)-2^w
theorem pack (w : ℕ) (z : Point n) (b : ∀ j,|z j|≤(2:ℤ)^w) : ∃ p : Grid n w,decode p=z := by
  have ge (j : Fin n) : 0≤z j+(2:ℤ)^w := by have h := (abs_le.mp (b j)).1; omega
  let p (j : Fin n) : Fin (2^(w+2)) := ⟨(z j+(2:ℤ)^w).toNat,by
    have bound := (abs_le.mp (b j)).2
    have hi : z j+(2:ℤ)^w<(2:ℤ)^(w+2) := by
      rw [pow_add]; norm_num
      have hp : 0<(2:ℤ)^w := by positivity
      omega
    exact_mod_cast (show ((z j+2^w).toNat:ℤ)<(2:ℤ)^(w+2) by rw [Int.toNat_of_nonneg (ge j)]; exact hi)⟩
  refine ⟨p,?_⟩; ext j; change ((z j+2^w).toNat:ℤ)-2^w=z j; rw [Int.toNat_of_nonneg (ge j)]; omega
def pass (f : Objective n) (p : Grid n (lengthBound f)) := decide ((∃ j,0<decode p j) ∧
    (∀ i j,dot (row f i j) (rational (decode p))=0) ∧ ∀ j,|decode p j|≤(2:ℤ)^lengthBound f)
theorem exists_pass (f : Objective n) (rad : ∃ d : Fin n → ℚ,d≠0 ∧ InKernel f d) :
    ∃ p,pass f p=true := by
  obtain ⟨z,nz,hz,b⟩ := short_vector f rad
  have choose (v : Point n) (p : ∃ j,0<v j) (k : InKernel f (rational v)) (bnd : ∀ j,|v j|≤(2:ℤ)^lengthBound f) :
      ∃ a,pass f a=true := by
    obtain ⟨a,eq⟩ := pack _ _ bnd
    refine ⟨a,?_⟩; unfold pass; rw [decide_eq_true_eq,eq]; exact ⟨p,k,bnd⟩
  by_cases pos : ∃ j,0<z j
  · exact choose z pos hz b
  · push_neg at pos
    have ex : ∃ j,z j<0 := by by_contra! h; exact nz (funext (fun j => le_antisymm (pos j) (h j)))
    obtain ⟨j,hj⟩ := ex
    apply choose (-z) ⟨j,neg_pos.mpr hj⟩
    · intro i k; change (∑ l,row f i k l*((-(z l):ℤ):ℚ))=0
      simp only [Int.cast_neg,mul_neg,Finset.sum_neg_distrib]; exact neg_eq_zero.mpr (hz i k)
    · intro i; simpa using b i
/-- Test successive candidates until the first acceptance. The counter charges one radical test per visit. -/
def scan {α : Type} (test : α → Bool) : List α → Option α × ℕ
  | [] => (none,0)
  | a::as => if test a then (some a,1) else
      let t := scan test as
      (t.1,t.2+1)
theorem scan_spec {α : Type} (test : α → Bool) (as : List α) :
    ((match (scan test as).1 with
      | none => ∀ a∈as,test a=false
      | some a => test a=true) ∧ (scan test as).2≤as.length) := by
  induction as with
  | nil => simp [scan]
  | cons a as ih =>
    obtain ⟨ih,k⟩ := ih
    cases ha : test a with
    | true => simp [scan,ha]
    | false =>
      simp only [scan,ha,Bool.false_eq_true,if_false,List.length_cons]
      refine ⟨?_,Nat.succ_le_succ k⟩
      cases h : (scan test as).1 with
      | none => rw [h] at ih; exact List.forall_mem_cons.mpr ⟨ha,ih⟩
      | some v => rw [h] at ih; exact ih

def codes (n w : ℕ) : List (Grid n w) := List.ofFn (fun i : Fin ((2^(w+2))^n) => finFunctionFinEquiv.symm i)
theorem codes_full (w : ℕ) (a : Grid n w) : a∈codes n w := List.mem_ofFn.mpr ⟨finFunctionFinEquiv a,finFunctionFinEquiv.symm_apply_apply a⟩
def search (f : Objective n) := scan (pass f) (codes n (lengthBound f))
theorem search_cost (f : Objective n) : (search f).2≤2^(n*(lengthBound f+2)) := by
  have h := (scan_spec (pass f) (codes n (lengthBound f))).2
  simpa only [search,codes,List.length_ofFn,←pow_mul,Nat.mul_comm (lengthBound f+2) n] using h
def find (f : Objective n) : Option (Point n) := (search f).1.map decode

theorem characterization (f : Objective n) :
    match find f with
    | none => ∀ d : Fin n → ℚ,InKernel f d → d=0
    | some v => (∃ i,0<v i) ∧ InKernel f (rational v) ∧ (∀ i,|v i|≤(2:ℤ)^lengthBound f) ∧
        ∀ x,evaluate (delta f v) x=(affineData f v).val x := by
  have check := (scan_spec (pass f) (codes n (lengthBound f))).1
  rw [show scan (pass f) (codes n (lengthBound f))=search f from rfl] at check
  cases h : (search f).1 with
  | none =>
    rw [h] at check; simp only [find,h,Option.map_none]
    intro d hd; by_contra e
    obtain ⟨p,hp⟩ := exists_pass f ⟨d,e,hd⟩
    exact Bool.noConfusion ((check p (codes_full _ p)).symm.trans hp)
  | some p =>
    rw [h] at check; simp only [find,h,Option.map_some]
    obtain ⟨pos,k,b⟩ := of_decide_eq_true (show decide _=true from check)
    exact ⟨pos,k,b,affine_of_kernel _ _ k⟩
theorem cardinality (n w : ℕ) : Fintype.card (Grid n w)=2^(n*(w+2)) := by
  simp only [Grid,Fintype.card_fun,Fintype.card_fin,←pow_mul]; rw [Nat.mul_comm]
theorem widths (f : Objective 4) (g : Objective 5) :
    lengthBound f=72*(2*inputWidth f+9) ∧ lengthBound g=151*(2*inputWidth g+9) := by
  exact ⟨rfl,rfl⟩

def four (f : Objective 4) : Option (Answer (Point 4)) :=
  (find f).map fun v => inDirection RankThreeMinimum.solve f v
attribute [local irreducible] find inDirection RankThreeMinimum.solve
theorem four_correct (f : Objective 4) :
    match four f with
    | none => ∀ d : Fin 4 → ℚ,InKernel f d → d=0
    | some a => Correct (evaluate f) nonneg a := by
  have h := characterization f
  cases e : find f with
  | none => simpa only [four,e,Option.map_none] using (show ∀ d,InKernel f d → d=0 by simpa only [e] using h)
  | some v =>
    rw [e] at h
    obtain ⟨pos,k,_,aff⟩ := h
    rw [four,e]; change Correct (evaluate f) nonneg (inDirection RankThreeMinimum.solve f v)
    unfold inDirection; dsimp only
    have low (g : Objective 4) : Good RankThreeMinimum.solve g := fun A hr => RankThreeMinimum.solve_correct _ A (by omega)
    split
    · exact quadraticChord_correct _ _ (low f) ⟨pos,‹_›⟩ _ _ aff
    · rename_i nn; push_neg at nn
      have nz : v≠0 := by rintro rfl; simpa using pos
      exact quadraticRay_correct _ _ (low f) (low _) nz nn _ _ aff
end CubicBoundedRadical

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicBoundedRadical.scan_spec, `CubicBoundedRadical.codes_full, `CubicBoundedRadical.search_cost, `CubicBoundedRadical.entry,
    `CubicBoundedRadical.scaled,
    `CubicBoundedRadical.agrees,
    `CubicBoundedRadical.short_vector,
    `CubicBoundedRadical.pack,
    `CubicBoundedRadical.exists_pass,
    `CubicBoundedRadical.characterization,
    `CubicBoundedRadical.cardinality,
    `CubicBoundedRadical.widths,
    `CubicBoundedRadical.four_correct]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
