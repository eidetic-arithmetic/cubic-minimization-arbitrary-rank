import CubicComponentHeight
import CubicIntegralChart
import CubicSupportedFacet

namespace CubicPolarChart
open CubicDeformedBox CubicMomentRows CubicComponentHeight CubicIntegerJets CubicPolyhedra CubicSingularJoins
open scoped BigOperators Topology
variable {n m : ℕ}

inductive Slot (m : ℕ) where
  | zero | one | var (j : Fin m)
  deriving DecidableEq
namespace Slot
def coeff : Slot m → ℤ | .zero => 0 | .one | .var _ => 1
def ex : Slot m → Exponent m | .zero | .one => 0 | .var j => axis j 1
def value (x : V m) : Slot m → ℝ | .zero => 0 | .one => 1 | .var j => x j
theorem spec (u : Slot m) (x : V m) : (u.coeff:ℝ)*power u.ex x=value x u := by
  cases u <;> simp [coeff,ex,value,power_axis,show power (0 : Exponent m) x=1 by simp [power]]
theorem deg (u : Slot m) : degree u.ex≤1 := by
  cases u <;> simp [ex,degree_axis,show degree (0 : Exponent m)=0 by simp [degree]]
theorem continuous_value (u : Slot m) : Continuous (fun x : V m => value x u) := by
  cases u <;> first | apply continuous_const | apply continuous_apply
theorem in_cube (u : Slot m) (x : V m) (hx : x∈box m) : 0≤value x u ∧ value x u≤1 := by
  cases u with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | one => exact ⟨zero_le_one,le_rfl⟩
  | var j => exact ⟨hx.1 j,hx.2 j⟩
end Slot

def triple (a b c : Fin n → Slot m) (k : ℤ) : Monomial n → ℤ × Exponent m
  | .cubic i j l => (k*(a i).coeff*(b j).coeff*(c l).coeff,(a i).ex+(b j).ex+(c l).ex)
  | _ => (0,0)
def terms (f : Input n) (a b c : Fin n → Slot m) : Terms m := f.map (fun t => triple a b c t.1 t.2)
def place (a : Fin n → Slot m) (v : V m) : V n := fun i => Slot.value v (a i)
def polarTerms (f : Input n) (u d : Fin n → Slot m) :=
  terms f d u u++terms f u d u++terms f u u d

theorem place_continuous (a : Fin n → Slot m) : Continuous (place a) := continuous_pi (fun i => Slot.continuous_value (a i))
theorem place_box (a : Fin n → Slot m) (v : V m) (hv : v∈box m) : place a v∈box n :=
  ⟨fun i => ((a i).in_cube v hv).1,fun i => ((a i).in_cube v hv).2⟩
theorem term_degree (f : Input n) (a b c : Fin n → Slot m) : ∀ t∈terms f a b c,degree t.2≤3 := by
  intro t ht; obtain ⟨⟨k,s⟩,_,rfl⟩ := List.mem_map.mp ht
  cases s with
  | cubic i j l =>
    change degree (_+_+_)≤3; rw [degree_add,degree_add]; have := (a i).deg; have := (b j).deg; have := (c l).deg; omega
  | _ => simp [triple,degree]
theorem term_eval (f : Input n) (a b c : Fin n → Slot m) (v : V m) :
    eval (terms f a b c) v=tri (objective f) (fun r : ℚ => (r:ℝ)) (place a v) (place b v) (place c v) := by
  have spec (k : ℤ) (s : Monomial n) :
      ((triple a b c k s).1:ℝ)*power (triple a b c k s).2 v=
        (k:ℝ)*atom (place a v) (place b v) (place c v) s := by
    cases s with
    | cubic i j l =>
      simp only [triple,Int.cast_mul,power_add,atom,place,←Slot.spec]; ring
    | _ => simp [triple,atom]
  simp [eval,terms,tri,objective,List.map_map,Function.comp_def,spec]
theorem polar_eval (f : Input n) (u d : Fin n → Slot m) (v : V m) :
    eval (polarTerms f u d) v=polar (objective f) (fun r : ℚ => (r:ℝ)) (place u v) (place d v) := by
  have ap (p q : Terms m) : eval (p++q) v=eval p v+eval q v := by simp [eval]
  simp only [polarTerms,ap,term_eval,polar]
theorem polar_degree (f : Input n) (u d : Fin n → Slot m) : ∀ t∈polarTerms f u d, degree t.2≤3 := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · rcases List.mem_append.mp h with h|h <;> exact term_degree _ _ _ _ t h
  · exact term_degree _ _ _ _ t h

def mass (f : Input n) := (f.map (fun t => |t.1|)).sum
theorem mass_nonneg (f : Input n) : 0≤ mass f := by induction f with | nil => rfl | cons t f ih => exact add_nonneg (abs_nonneg _) ih
theorem term_mass (f : Input n) (a b c : Fin n → Slot m) : weight (terms f a b c)≤ mass f := by
  induction f with
  | nil => simp [weight,terms,mass]
  | cons t f ih =>
    change |(triple a b c t.1 t.2).1|+weight (terms f a b c)≤|t.1|+mass f
    apply add_le_add _ ih
    cases t.2 with
    | cubic i j l => simp only [triple]; cases a i <;> cases b j <;> cases c l <;> simp [Slot.coeff]
    | _ => simp [triple]
theorem polar_mass (f : Input n) (u d : Fin n → Slot m) : weight (polarTerms f u d)≤3*mass f := by
  have ap (p q : Terms m) : weight (p++q)=weight p+weight q := by simp [weight]
  simp only [polarTerms,ap]
  linarith [term_mass f d u u,term_mass f u d u,term_mass f u u d]

def cap (m : ℕ) (f : Input n) := CubicPencilHeight.cap (CubicPenaltyPencil.I m) (7+24*mass f)
theorem cap_nonneg (m : ℕ) (f : Input n) : 0≤cap m f := by
  have := mass_nonneg f; unfold cap CubicPencilHeight.cap; positivity
theorem gap_le (f : Input n) (u d : Fin n → Slot m) :
    CubicPenaltyPencil.gapCap (polarTerms f u d) (terms f d d d)≤cap m f := by
  have P := polar_mass f u d; have Q := term_mass f d d d
  unfold CubicPenaltyPencil.gapCap cap CubicPencilHeight.cap
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ _ (by linarith) _
  have := weight_nonneg (polarTerms f u d); have := weight_nonneg (terms f d d d); omega

end CubicPolarChart
