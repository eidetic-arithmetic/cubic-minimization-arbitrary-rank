import TernaryMixedFibers
import TranslatedCubicNorm

/-! Checked entry points on sparse inputs. A failed test returns no answer;
a returned answer always has its full lattice semantics. -/
namespace TernaryCubicOptimizer
open CubicPolyhedra RationalProjection IntegerLineOptimizer TernarySlices CubicDifferences
open OneRecessionDirection QuadraticPullback CubicOrthantReduction

def translatedShape (f : Objective 3) (a : ℚ) : Fin 3 → ℚ :=
  fun i => coefficient f [i,i]/(![(3:ℚ),6,12] i*a)

def candidate (f : Objective 3) (g : Objective 3) (k : ℚ) : Objective 3 :=
  (evaluate f 0-k*evaluate g 0,.constant)::scale k g

def same (f g : Objective 3) := zeroTest (f++scale (-1) g)

theorem same_eval {f g : Objective 3} (h : same f g=true) (x : Point 3) :
    evaluate f x=evaluate g x := by
  have he := zero_eval h x
  rw [eval_append,eval_scale] at he; linarith

theorem revalue {X : Type*} (F G : X → ℚ) (D : X → Prop) (a : Answer X) {b k : ℚ}
    (hk : 0<k) (he : ∀ x,F x=b+k*G x) (h : Correct G D a) : Correct F D a := by
  cases a with
  | empty => exact h
  | minimum x =>
    refine ⟨h.1,fun y hy => ?_⟩
    rw [he,he]; exact add_le_add_left (mul_le_mul_of_nonneg_left (h.2 y hy) hk.le) _
  | unbounded =>
    intro U
    obtain ⟨x,hx,hh⟩ := h ((U-b)/k)
    have hl := (lt_div_iff₀ hk).1 hh
    exact ⟨x,hx,by rw [he]; linarith⟩

theorem denominator_pos (d : Fin 3 → ℚ) : 0<denominator d := Finset.prod_pos (fun i _ => (d i).den_pos)

def tryNorm (f : Objective 3) : Option (Answer (Point 3)) :=
  let a := coefficient f [0,0,0]
  let d := translatedShape f a
  let D := denominator d
  let g := TranslatedCubicNorm.poly D (integral d)
  let k := a/(D:ℚ)^3
  if 0<a && same f (candidate f g k) then some (TranslatedCubicNorm.solve D (denominator_pos d) (integral d)) else none

theorem norm_sound (f : Objective 3) {r} (h : tryNorm f=some r) : Correct (evaluate f) nonneg r := by
  unfold tryNorm at h
  dsimp only at h
  split at h
  · rename_i hm
    cases h
    obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp hm
    let a := coefficient f [0,0,0]
    let d := translatedShape f a
    let D := denominator d
    let g := TranslatedCubicNorm.poly D (integral d)
    let k := a/(D:ℚ)^3
    have hs := TranslatedCubicNorm.solve_correct D (denominator_pos d) (integral d)
    have hp : 0<a := of_decide_eq_true ha
    have hd : (0:ℚ)<D := by exact_mod_cast denominator_pos d
    apply revalue (evaluate f) (evaluate g) nonneg _ (k:=k) (b:=evaluate f 0-k*evaluate g 0) (div_pos hp (pow_pos hd _)) _ hs
    intro x
    have hx := same_eval he x
    change evaluate f x=(evaluate f 0-k*evaluate g 0)*1+evaluate (scale k g) x at hx
    simpa only [mul_one,eval_scale] using hx
  · cases h

def directions (f : Objective 3) (vs : List (Point 3)) : Option (Answer (Point 3)) :=
  vs.findSome? (TernaryMixedFibers.along f)

theorem directions_sound (f : Objective 3) (vs : List (Point 3)) {r} (h : directions f vs=some r) :
    Correct (evaluate f) nonneg r := by
  induction vs with
  | nil => cases h
  | cons v vs ih =>
    cases hv : TernaryMixedFibers.along f v with
    | none => exact ih (by simpa [directions,List.findSome?,hv] using h)
    | some a =>
      have he : a=r := Option.some.inj (by simpa [directions,List.findSome?,hv] using h)
      exact he ▸ TernaryMixedFibers.along_sound f v hv

def orthantAttempt (f : Objective 3) (D : ℕ) (vs : List (Point 3)) : Option (Answer (Point 3)) :=
  if degreeTest f then some (TernaryQuadratic.inThree (quadraticPart f))
  else (tryNorm f).orElse fun _ => (directions f vs).orElse fun _ => TernaryCoercive.run f D

theorem attempt_sound (f : Objective 3) (D : ℕ) (vs : List (Point 3)) {r}
    (h : orthantAttempt f D vs=some r) : Correct (evaluate f) nonneg r := by
  by_cases hd : degreeTest f=true
  · have he : TernaryQuadratic.inThree (quadraticPart f)=r := Option.some.inj (by simpa [orthantAttempt,hd] using h)
    rw [← he,← funext (quadraticPart_eval f ((degreeTest_correct f).1 hd))]
    exact TernaryQuadratic.inThree_correct _ (quadraticPart_low f)
  cases hn : tryNorm f with
  | some a =>
    have he : a=r := Option.some.inj (by simpa [orthantAttempt,hd,hn] using h)
    exact he ▸ norm_sound f hn
  | none =>
    cases hv : directions f vs with
    | some a =>
      have he : a=r := Option.some.inj (by simpa [orthantAttempt,hd,hn,hv] using h)
      exact he ▸ directions_sound _ _ hv
    | none => exact TernaryCoercive.run_sound _ _ (by simpa [orthantAttempt,hd,hn,hv] using h)

def onRaw (f : Objective 3) (D : ℕ) (vs : List (Point 3)) := orthantAttempt (compact f) D vs

theorem onRaw_sound (f : Objective 3) (D : ℕ) (vs : List (Point 3)) {a}
    (h : onRaw f D vs=some a) : Correct (evaluate f) nonneg a := by
  simpa only [funext (compact_eval f)] using attempt_sound (compact f) D vs h

def localAttempt (D : ℕ) (vs : List (Point 3)) : CertifiedCellOptimizer.LocalSolver
  | 3,f => (onRaw f D vs).map (transport TernaryQuadratic.toNatPoint)
  | k,f => if k≤2 then some (TernaryQuadratic.binaryRun k f) else none

theorem local_sound (D : ℕ) (vs : List (Point 3)) : CertifiedCellOptimizer.Sound (localAttempt D vs) := by
  intro k f r h
  match k with
  | 0 | 1 | 2 =>
    cases h
    exact TernaryQuadratic.binaryRun_correct _ (by decide) f
  | 3 =>
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact TernaryQuadratic.toNat_correct _ (onRaw_sound f D vs ha)
  | k+4 => simp [localAttempt] at h

def checkedSolve : {n : ℕ} → Objective n → HPoly n → ℕ → List (Point 3) → Option (Answer (Point n))
  | 3,f,A,D,vs => if A=orthant 3 then onRaw f D vs else CertifiedCellOptimizer.solve (localAttempt D vs) f A
  | _,f,A,D,vs => CertifiedCellOptimizer.solve (localAttempt D vs) f A

theorem checkedSolve_sound {n : ℕ} (f : Objective n) (A : HPoly n) (D : ℕ) (vs : List (Point 3)) {a}
    (h : checkedSolve f A D vs=some a) : Correct (evaluate f) (fun x => inPoly A (rational x)) a := by
  match n with
  | 0 | 1 | 2 | _+4 => exact CertifiedCellOptimizer.solve_sound (local_sound D vs) f A h
  | 3 =>
    by_cases ha : A=orthant 3
    · subst A
      simp only [checkedSolve,if_true] at h
      simpa only [orthant_spec] using onRaw_sound f D vs h
    · exact CertifiedCellOptimizer.solve_sound (local_sound D vs) f A (by simpa only [checkedSolve,if_neg ha] using h)

end TernaryCubicOptimizer
