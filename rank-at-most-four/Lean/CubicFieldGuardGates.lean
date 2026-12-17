import CubicNormPolyhedron
import CubicBooleanChecks

namespace CubicFieldGuardGates
open CubicGateArithmetic CubicSignedGates CubicGateFormulas CubicNormGates CubicNormPolyhedron
open CubicCertificateLattice CubicNormCertificates CubicRawNorm
set_option pp.maxSteps 600

inductive Slot where
  | a | b | c | k | d | gain | bias | ceiling | denominator | numT | denT | m (i j : Fin 3)
abbrev I := Slot
private abbrev v (i : I) := T.input i
private def cn : ℕ → T I | 0 => .zero | k+1 => .add (cn k) .one
private theorem cn_int (x : I → ℤ) (n : ℕ) : (cn n).int x=(n:ℤ) := by
  induction n with | zero => rfl | succ n ih => simp [cn,T.int,ih]
private def sq (t : T I) := T.mul t t
private def cube (t : T I) := T.mul (sq t) t
private def sub (x y : T I) := T.add x (.neg y)
private def root (t : T I) := sub (cube t) (.add (v .a) (.add (.mul (v .b) t) (.mul (v .c) (sq t))))
private def disc : T I :=
  let a := v .a; let b := v .b; let c := v .c
  sub (sub (sub (.add (.mul (sq c) (sq b)) (.mul (cn 4) (cube b)))
    (.mul (.mul (cn 4) (cube c)) a)) (.mul (cn 27) (sq a))) (.mul (.mul (.mul (cn 18) a) b) c)
private def lt (a b : T I) := F.neg (.le b a)
private theorem lt_spec (a b : T I) (x : I → ℤ) : (lt a b).int x=true ↔ a.int x<b.int x := by
  simp only [lt,F.int,Bool.not_eq_true',decide_eq_false_iff_not,not_le]
private theorem discr_spec (x : I → ℤ) : disc.int x=discr (x .a) (x .b) (x .c) := by
  simp only [disc,sub,sq,cube,T.int,cn_int,v,discr]; ring
private theorem root_spec (t : T I) (x : I → ℤ) :
    (root t).int x=evalOrder (x .a) (x .b) (x .c) (t.int x) := by simp [root,sub,sq,cube,T.int,v,evalOrder]; ring

def field : F I := .both (lt disc .zero) (.both (lt (root (v .k)) .zero) (lt .zero (root (.add (v .k) .one))))
theorem field_spec (x : I → ℤ) : field.int x=fieldTest (x .a) (x .b) (x .c) (x .k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [field,fieldTest,F.int,Bool.and_eq_true,lt_spec,discr_spec,root_spec,T.int,v,decide_eq_true_eq]

private def det3 (A : Fin 3 → Fin 3 → T I) : T I :=
  let t (i j k : Fin 3) := T.mul (A 0 i) (.mul (A 1 j) (A 2 k))
  sub (.add (t 0 1 2) (.add (t 1 2 0) (t 2 0 1))) (.add (t 2 1 0) (.add (t 1 0 2) (t 0 2 1)))
private theorem det_spec (x : I → ℤ) :
    (det3 (fun i j => v (.m i j))).int x=Matrix.det ((fun i j => x (.m i j)) : Matrix (Fin 3) (Fin 3) ℤ) := by
  simp [det3,sub,v,T.int,Matrix.det_fin_three]; ring

def guard : F I :=
  .both field (.both (.neg (CubicGateFormulas.eq (det3 (fun i j => v (.m i j))) .zero))
    (.both (lt .zero (v .d)) (.both (.le .zero (v .gain)) (.both (lt .zero (v .denT))
      (.le (.mul (.add (.mul (v .gain) (v .ceiling)) (v .bias)) (v .denT))
        (.mul (.mul (v .d) (v .denominator)) (v .numT)))))))

def Header (x : I → ℤ) : Prop :=
  fieldTest (x .a) (x .b) (x .c) (x .k)=true ∧
    Matrix.det ((fun i j => x (.m i j)) : Matrix (Fin 3) (Fin 3) ℤ)≠0 ∧ 0<x .d ∧ 0≤x .gain ∧
    0<x .denT ∧ (x .gain*x .ceiling+x .bias)*x .denT≤x .d*x .denominator*x .numT

theorem guard_spec (x : I → ℤ) : guard.int x=true ↔ Header x := by
  have nz (g : T I) : (F.neg (CubicGateFormulas.eq g .zero)).int x=true ↔ g.int x≠0 := by
    have e := eq_int g .zero x
    simp only [F.int,Bool.not_eq_true',←Bool.not_eq_true] at *
    exact not_congr e
  simp only [guard,Header,field_spec,F.int,Bool.and_eq_true,lt_spec,T.int,v,decide_eq_true_eq]
  simp only [F.int,Bool.not_eq_true',← Bool.not_eq_true,eq_int,det_spec,T.int]

theorem measured (x : I → ZWord) (w : ℕ) (h : ∀ i,width (x i)≤w) :
    ((guard.bits x).1=true ↔ Header (val ∘ x)) ∧ (guard.bits x).2≤guard.work*(w+1)^2 := by
  obtain ⟨eq,cost⟩ := formula guard x w h
  exact ⟨eq ▸ guard_spec (val ∘ x),cost⟩

end CubicFieldGuardGates
