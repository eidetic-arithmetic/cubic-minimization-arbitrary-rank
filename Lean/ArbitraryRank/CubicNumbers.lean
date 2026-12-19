import CubicRealRoots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Infinite

/-! Algebraic numbers with one chosen real place of the base field.
Only numbers algebraic over the rationals are transported between the
ordered ultrapower and the complex field. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open Polynomial Hyperreal ArchimedeanClass
open scoped ComplexConjugate

abbrev K := ↥(algebraicClosure ℚ ℂ)
abbrev G := K ≃ₐ[ℚ] K

def embed : K →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val
theorem emb_inj : Function.Injective embed := embed.injective

def conjugator : ℂ →ₐ[ℚ] ℂ where
  toRingHom := starRingEnd ℂ
  commutes' q := map_ratCast (starRingEnd ℂ) q

def realH : ℝ →ₐ[ℚ] ℝ* where
  toRingHom := coeRingHom.toRingHom
  commutes' q := map_ratCast coeRingHom q
def realC : ℝ →ₐ[ℚ] ℂ where
  toRingHom := Complex.ofRealHom
  commutes' q := map_ratCast Complex.ofRealHom q

theorem pull_alg {R S : Type} [Field R] [Field S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) {x : R} (h : IsAlgebraic ℚ (f x)) : IsAlgebraic ℚ x := by
  obtain ⟨p,hp,he⟩ := h
  have hi : Function.Injective f := f.injective
  exact ⟨p,hp,hi (by rwa [← aeval_algHom_apply f,map_zero])⟩

def bar (a : K) : K :=
  ⟨conjugator (embed a),mem_algebraicClosure_iff.mpr
    (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom embed).algHom conjugator)⟩

theorem bar_apply (a : K) : embed (bar a) = conj (embed a) := rfl
theorem bar_bar (a : K) : bar (bar a) = a := emb_inj (by simp [bar_apply])

def cc : G where
  toFun := bar
  invFun := bar
  left_inv := bar_bar
  right_inv := bar_bar
  map_add' x y := emb_inj (by simp only [bar_apply,map_add])
  map_mul' x y := emb_inj (by simp only [bar_apply,map_mul])
  commutes' q := emb_inj (by rw [bar_apply,AlgHom.commutes];simp)

theorem cc_apply (a : K) : embed (cc a) = conj (embed a) := rfl
@[simp] theorem cc_cc (a : K) : cc (cc a) = a := bar_bar a
@[simp] theorem cc_symm : cc.symm = cc := rfl

def ii : K := by
  refine ⟨Complex.I,mem_algebraicClosure_iff.mpr ⟨X^2+1,?_,?_⟩⟩
  · intro h
    have h0 := congrArg (eval (0 : ℚ)) h
    simp at h0
  · simp [Complex.I_sq]

theorem embed_ii : embed ii = Complex.I := rfl
@[simp] theorem ii_sq : ii^2 = -1 := emb_inj (by simp [embed_ii,Complex.I_sq])
@[simp] theorem cc_ii : cc ii = -ii := emb_inj (by simp [cc_apply,embed_ii])
theorem ii_ne : ii ≠ 0 := fun h => Complex.I_ne_zero (show embed ii = 0 by rw [h,map_zero])

variable {a b z : K} {x y : ℝ*}

def Corresponds (x : ℝ*) (a : K) : Prop := ∃ r, realH r = x ∧ realC r = embed a
abbrev Rel := Corresponds

namespace Corresponds

theorem alg (h : Rel x a) : Alg x := by
  obtain ⟨r,rfl,hr⟩ := h
  have ha : IsAlgebraic ℚ (realC r) := hr.symm ▸
    (show IsAlgebraic ℚ (embed a) from mem_algebraicClosure_iff.mp a.property)
  exact alg_of_algebraic ((pull_alg realC ha).algHom realH)

theorem real (h : Rel x a) : cc a = a := by
  obtain ⟨r,-,hr⟩ := h
  apply emb_inj
  rw [cc_apply,← hr]
  exact Complex.conj_ofReal _

theorem right (h : Rel x a) (h' : Rel x b) : a = b := by
  obtain ⟨r,hr,hr'⟩ := h
  obtain ⟨s,hs,hs'⟩ := h'
  obtain rfl := realH.injective (hr.trans hs.symm)
  exact emb_inj (hr'.symm.trans hs')

theorem left (h : Rel x a) (h' : Rel y a) : x = y := by
  obtain ⟨r,hr,hr'⟩ := h
  obtain ⟨s,hs,hs'⟩ := h'
  obtain rfl := realC.injective (hr'.trans hs'.symm)
  exact hr.symm.trans hs

theorem zero : Rel 0 0 := ⟨0,map_zero _,by rw [map_zero,map_zero]⟩
theorem one : Rel 1 1 := ⟨1,map_one _,by rw [map_one,map_one]⟩
theorem rat (q : ℚ) : Rel q q := ⟨q,map_ratCast _ _,by rw [map_ratCast,map_ratCast]⟩
theorem nat (n : ℕ) : Rel n n := ⟨n,map_natCast _ _,by rw [map_natCast,map_natCast]⟩
theorem int (n : ℤ) : Rel n n := ⟨n,map_intCast _ _,by rw [map_intCast,map_intCast]⟩

theorem add (h : Rel x a) (h' : Rel y b) : Rel (x+y) (a+b) := by
  obtain ⟨r,rfl,hr⟩ := h
  obtain ⟨s,rfl,hs⟩ := h'
  exact ⟨r+s,map_add _ _ _,by rw [map_add,hr,hs,map_add]⟩

theorem sub (h : Rel x a) (h' : Rel y b) : Rel (x-y) (a-b) := by
  obtain ⟨r,rfl,hr⟩ := h
  obtain ⟨s,rfl,hs⟩ := h'
  exact ⟨r-s,map_sub _ _ _,by rw [map_sub,hr,hs,map_sub]⟩

theorem mul (h : Rel x a) (h' : Rel y b) : Rel (x*y) (a*b) := by
  obtain ⟨r,rfl,hr⟩ := h
  obtain ⟨s,rfl,hs⟩ := h'
  exact ⟨r*s,map_mul _ _ _,by rw [map_mul,hr,hs,map_mul]⟩

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℝ*} {v : ι → K}
    (h : ∀ i ∈ s, Rel (u i) (v i)) : Rel (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem iff (h : Rel x a) (h' : Rel y b) : x = y ↔ a = b :=
  ⟨fun e => h.right (e.symm ▸ h'),fun e => h.left (e.symm ▸ h')⟩

theorem zero_iff (h : Rel x a) : x = 0 ↔ a = 0 := h.iff zero
end Corresponds

theorem exists_right (h : Alg x) : ∃ a, Rel x a := by
  have hr : realH (stdPart x) = x := h.std
  have ha : IsAlgebraic ℚ (realH (stdPart x)) := hr.symm ▸ h.algebraic
  exact ⟨⟨_,mem_algebraicClosure_iff.mpr ((pull_alg realH ha).algHom realC)⟩,_,hr,rfl⟩

theorem exists_left (h : cc a = a) : ∃ x, Rel x a := by
  have hh : conj (embed a) = embed a := by rw [← cc_apply,h]
  exact ⟨_,(embed a).re,rfl,Complex.conj_eq_iff_re.mp hh⟩

theorem fixed_iff (a : K) : (∀ g : G, g a = a) ↔ ∃ q : ℚ, (q : K) = a :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) a).symm

theorem orbit_finite (a : K) : (Set.range (fun g : G => g a)).Finite := by
  classical
  obtain ⟨p,hp,he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
  refine ((p.aroots K).toFinset.finite_toSet.subset ?_)
  rintro _ ⟨g,rfl⟩
  exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp,by rw [aeval_algHom_apply,he,map_zero]⟩)

#print axioms fixed_iff
end CubicMin.Galois
