import CubicQRepeat

/-! Coefficient arrays for univariate polynomials with parameters. Each array carries a uniform degree bound which is allowed to depend on the discrete input. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Polynomial
variable {A B C : Zone}

def models (v : Input) (p : ℝ[X]) (s : List Code) :=
  p.natDegree < s.length ∧ ∀ i (h : i < s.length), rep v (p.coeff i) s[i]

def Series (A : Zone) (f : A → ℝ[X]) := Build A fun p => models (A.env p) (f p)

namespace Series
variable {f g : A → ℝ[X]} {n : A → ℕ}

theorem pull (h : Series A f) (j : Wire B A) : Series B (fun p => f (j p)) := by
  obtain ⟨v,hv,ev⟩ := h
  exact ⟨_,j.see hv,fun p => by dsimp only;rw [← j.env];exact ev (j p)⟩

theorem congr (h : Series A f) (he : ∀ p, f p = g p) : Series A g :=
  (funext he : f = g) ▸ h

theorem bound (h : Series A f) : ∃ m, Seen A m ∧ ∀ p, (f p).natDegree ≤ m p := by
  obtain ⟨v,hv,ev⟩ := h
  exact ⟨_,hv.length,fun p => (ev p).1.le⟩

theorem coeff (h : Series A f) (hn : Seen A n) :
    Expr A (fun p => (f p).coeff (n p)) := by
  obtain ⟨v,hv,ev⟩ := h
  refine ⟨_,hv.atD hn [([],pzero,pone)],fun p => ?_⟩
  dsimp only
  by_cases hi : n p < (v p).length
  · rw [List.getElem?_eq_getElem hi]
    exact (ev p).2 _ hi
  have he := le_of_not_gt hi
  rw [List.getElem?_eq_none he,coeff_eq_zero_of_natDegree_lt ((ev p).1.trans_le he)]
  simp [rep,valid]

theorem make (hn : Seen A n) (hd : ∀ p, (f p).natDegree ≤ n p)
    (body : ∀ {B : Zone} (j : Wire B A) (i : B → ℕ), Seen B i →
       Expr B fun p => (f (j p)).coeff (i p)) : Series A f := by
  have hh := Build.each (P := fun p i => rep (A.env p) ((f p).coeff i)) hn.succ (by
    intro B j i hi _
    obtain ⟨v,hv,ev⟩ := body j i hi
    exact ⟨_,hv,fun p => by dsimp only;rw [j.env];exact ev p⟩)
  obtain ⟨v,hv,ev⟩ := hh
  exact ⟨_,hv,fun p => ⟨(ev p).1.symm ▸ Nat.lt_succ_of_le (hd p),(ev p).2⟩⟩

theorem iterate {r : A → ℕ → ℝ[X]} (hn : Seen A n)
    (start : Series A fun p => r p 0)
    (step : ∀ {B : Zone} (j : Wire B A) (i : B → ℕ), Seen B i → (∀ p, i p < n (j p)) →
        Series B (fun p => r (j p) (i p)) → Series B (fun p => r (j p) (i p+1))) :
    Series A (fun p => r p (n p)) := by
  refine Build.iterate (P := fun p m => models (A.env p) (r p m)) hn start ?_
  intro B j i v hi hv he hh
  have h : Series B (fun p => r (j p) (i p)) :=
    ⟨_,hv,fun p => by dsimp only;rw [← j.env];exact hh p⟩
  obtain ⟨w,hw,ew⟩ := step j i hi he h
  exact ⟨_,hw,fun p => by dsimp only;rw [j.env];exact ew p⟩
end Series

theorem Says.natEq {i j : A → ℕ} (a : Seen A i) (b : Seen A j) :
    Says A (fun p => i p = j p) :=
  (Says.known (a.testEq b)).congr fun _ => beq_iff_eq

theorem Says.natLe {i j : A → ℕ} (a : Seen A i) (b : Seen A j) :
    Says A (fun p => i p ≤ j p) :=
  (Says.known (a.testLe b)).congr fun _ => decide_eq_true_iff

#print axioms Series.coeff
#print axioms Series.make
#print axioms Series.iterate
end CubicMin.Machine.QE
