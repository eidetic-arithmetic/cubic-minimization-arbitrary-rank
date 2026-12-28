import Squares.FiberDet

/-!
Effective coercivity in arbitrary dimension. A determinant test handles
lines in individual fibres. At infinity one can search either for a
linear lower bound in the parameter or for a polynomial obstruction.
-/

namespace Squares.One.Search.Family
open Curve Filter Set
variable {I : Type} [Fintype I] [DecidableEq I] (F : Family I)

def Proper := ∀ m, {p : ℤ × (I → ℤ) | 0 ≤ p.1 ∧ F.val p.1 p.2 ≤ m}.Finite

def Growth := ∃ D : ℤ, 0 < D ∧ ∃ K, ∀ x ≥ 0, ∀ z, x ≤ D * F.val x z + K
def Level := ∃ a s : ℤ, (0 ≤ a ∧ 0 < s) ∧ ∃ (m : ℤ) (v : I → Curve),
  ∀ t ≥ 0, F.val (a+s*t) (fun i => v i t) = m

omit [DecidableEq I] in
theorem proper_spec : F.Proper ↔ F.spec.Coercive := by
  simp only [Proper,Problem.Coercive,spec_val]

omit [DecidableEq I] in
theorem Proper.growth (h : F.Proper) : F.Growth := by
  simpa only [Growth,spec_val] using (F.proper_spec.mp h).linear

theorem Proper.regular (h : F.Proper) : ∀ x ≥ 0, F.determinant x ≠ 0 := by
  have ok := (Problem.coercive_iff _).mp (F.proper_spec.mp h)
  intro x hx
  rw [determinant_eval,ne_eq,← constant_iff F.spec.symm F.spec.pos (Problem.no_fall ok.1 hx)]
  exact Problem.no_constant ok.2 hx

theorem small_fiber (reg : ∀ x ≥ 0, F.determinant x ≠ 0) (b : ¬F.Unbounded)
    (x : ℤ) (hx : 0 ≤ x) (m : ℤ) : {z | F.spec.val x z ≤ m}.Finite := by
  have hf := Problem.no_fall (Q := F.spec)
    (fun e => b (F.unbounded_spec.mpr e.unbounded)) hx
  have det := reg x hx
  rw [determinant_eval,ne_eq,← constant_iff F.spec.symm F.spec.pos hf] at det
  simpa only [Problem.val,le_sub_iff_add_le] using
    fixed_finite F.spec.symm F.spec.pos hf det (m-Polynomial.eval x F.spec.c)

theorem proper_iff (reg : ∀ x ≥ 0, F.determinant x ≠ 0) :
    F.Proper ↔ F.Growth := by
  refine ⟨Proper.growth _,?_⟩
  rintro ⟨D,hD,K,h⟩
  have b : ¬F.Unbounded := by
    intro bad
    obtain ⟨x,hx,z,hz⟩ := bad (min 0 (-K))
    have e := h x hx z
    have aux := mul_le_mul_of_nonpos_right (show 1 ≤ D from hD)
      (show F.val x z ≤ 0 by omega)
    omega
  exact F.proper_spec.mpr (Problem.linear_finite hD (K := K)
    (by simpa only [spec_val] using h) (F.small_fiber reg b))

theorem improper_iff (reg : ∀ x ≥ 0, F.determinant x ≠ 0) :
    ¬F.Proper ↔ F.Unbounded ∨ F.Level := by
  constructor
  · intro h
    by_cases b : F.Unbounded
    · exact Or.inl b
    have hu : ¬F.spec.Escapes := fun e => b (F.unbounded_spec.mpr e.unbounded)
    have level : F.spec.Flat := by
      by_contra nope
      exact h (F.proper_spec.mpr ((Problem.coercive_iff _).mpr ⟨hu,nope⟩))
    obtain ⟨a,s,ha,hs,v,m,inj,hit⟩ := level
    rcases hs.eq_or_lt with eq|lt
    · subst s
      have small := F.small_fiber reg b a ha m
      have hi : Function.Injective (fun t => evalVec t v) := by
        intro t u htu
        exact inj (by simp [htu])
      have fin : (Ici (0:ℤ)).Finite := Finite.of_injOn (f := fun t => evalVec t v)
        (fun n hn => by simpa using (hit n hn).le) hi.injOn small
      exact False.elim (Ici_infinite (0:ℤ) fin)
    refine Or.inr ⟨a,s,⟨ha,lt⟩,m,fun i => ofPoly (v i),fun t ht => ?_⟩
    have e := hit _ ht
    rw [spec_val] at e
    exact e
  rintro (h|⟨a,s,⟨ha,hs⟩,m,v,hit⟩) hc
  · exact (F.proper_spec.mp hc).bounded (F.unbounded_spec.mp h)
  apply (F.proper_spec.mp hc).no_flat
  refine ⟨a,s,ha,hs.le,fun i => (v i).poly,m,?_,fun t ht => ?_⟩
  · intro x y h
    exact mul_left_cancel₀ hs.ne' (add_left_cancel (congrArg Prod.fst h))
  · have e : evalVec t (fun i => (v i).poly) = fun i => v i t := funext fun i => eval_poly _ _
    rw [spec_val,e]
    exact hit t ht

def tilt (D K : ℤ) : Family I where
  G i j := k D * F.G i j
  b i := k D * F.b i
  c := k D * F.c+k K-var
  symm i j x := by rw [prod_run,F.symm i j]; rfl

omit [DecidableEq I] in
theorem tilt_val (D K x : ℤ) (z : I → ℤ) :
    (F.tilt D K).val x z = D * F.val x z + K - x := by
  simp only [val,value,tilt,row,priceAt,plus_run,prod_run,k_run,sub_run,var_run,mul_add,
    mul_assoc,Finset.mul_sum]
  ring

def growthSearch : Seek F.Growth :=
  ((Supply.coded ℤ).some fun D => (Seek.check (0 < D)).both
    ((Supply.coded ℤ).some fun K => (F.tilt D K).positive)).iff (by
      simp only [Growth,Good,Low,tilt_val,sub_nonneg])

def levelSearch : Seek F.Level :=
  (Supply.coded ℤ).some fun a => (Supply.coded ℤ).some fun s =>
    (Seek.check (0 ≤ a ∧ 0 < s)).both ((Supply.coded ℤ).some fun m =>
      (book.vec I).some fun v => (F.read (k a+k s*var) v).eqRay (k m))

def coercive : Decidable F.Proper :=
  let _ := F.regular
  if h : ∀ x ≥ 0, F.determinant x ≠ 0 then
    (F.growthSearch.iff (F.proper_iff h).symm).decideBy
      ((F.descent.either F.levelSearch).iff (F.improper_iff h).symm)
  else .isFalse fun hc => h (hc.regular F)

end Squares.One.Search.Family
