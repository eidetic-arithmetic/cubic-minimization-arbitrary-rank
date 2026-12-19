import CubicRankGroup
import CubicLogReal

/-! A single one-sided computability input on strict signs of algebraic powers. Only negative certificates for matrices with a logarithmic envelope need be complete. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

namespace Powers
open Galois
variable {m l : ℕ} {ι κ : Type} {f : Marked ι} {c : Cover f (Fin m)}
  {w : ℕ} {x y : Space ι}

def array (D : Dialect) (l m w : ℕ) (i : Fin l) (j : Fin m) : ℝ* :=
  D.coeff (fieldAt (fieldAt w i.val) j.val)

theorem array_all (D : Dialect) {X : Fin l → Fin m → ℝ*} (h : ∀ i j, Alg (X i j)) :
    ∃ w, array D l m w = X := by
  choose v hv using fun i j => D.all _ (h i j)
  exact ⟨arrayCode fun i => arrayCode (v i),by funext i j;simp [array,hv]⟩

/-- Codes are (number of columns, bases, number of rows, coefficients, proof).
There are no data about polyhedra, cubic forms, or minimization in this hypothesis.
The verifier may remain silent off the promise. -/
structure Refutations (D : Dialect) where
  check : ℕ × ℕ × ℕ × ℕ × ℕ → Bool
  computes : Computable check
  sound : ∀ m a l q t, check (m,a,l,q,t) = true →
    ¬ SignQuery (array D m m a) (array D l m q)
  complete : ∀ m a l q (M : Fin m → Fin m → ℝ), expTable M = array D m m a →
    LogEnvelope (realOp M) → ¬ SignQuery (array D m m a) (array D l m q) →
      ∃ t, check (m,a,l,q,t) = true

namespace Refutations
variable (U : Refutations D)

/-- In a negative certificate, the displayed rows must agree with the
projected normalized point. The same linear forms must have had strictly
positive values on the original leading part. -/
def Match (D : Dialect) (c : Cover f (Fin m)) (l q : ℕ) (x y : Space ι) : Prop :=
  ∀ j : Fin l, ∃ u : Form ι, StdL u ∧ 0 < u (c.lead x) ∧
    ∀ i, u ((c.d i).A y) = array D l m q j i

def Allows (c : Cover f (Fin m)) (w b : ℕ) (x y : Space ι) : Prop :=
  ∀ l ≤ b, ∀ q ≤ b, ∀ t ≤ b, U.check (m,w,l,q,t) = true →
    ¬ Match (D := D) c l q x y

theorem allows (a : c.UnitBasis) (ha : a.bases = array D m m w)
    {h : Op ι} (hh : Generated a.gen h) (he : h y = x) (b) : U.Allows c w b x y := by
  intro l _ q _ t _ ht hp
  choose u _ hu hv using hp
  have hi := (a.hit u y).mp ⟨h,hh,by rw [he];exact hu⟩
  have hf : (fun j i => u j ((c.d i).A y)) = array D l m q :=
    funext fun j => funext (hv j)
  rw [ha,hf] at hi
  exact U.sound _ _ _ _ _ ht hi

variable [Fintype ι] [Fintype κ] {W : κ → Form ι}

/-- A single finite cutoff works for each fixed normalized lattice
point and each fixed finite family of walls. There is no need to bound
the codes of coefficients uniformly in the outer search parameter. -/
theorem eventual_hit (a : c.UnitBasis) (ha : a.bases = array D m m w)
    (he : LogEnvelope (realOp a.M)) (hw : ∀ j, AlgL (W j)) (hy : ZedV y) :
    ∃ d, ∀ b ≥ d, ∀ x, U.Allows c w b x y → (∀ j, 0 < W j (c.lead x)) → a.group.Hit W y := by
  by_cases hh : a.group.Hit W y
  · exact ⟨0,fun _ _ _ _ _ => hh⟩
  let l := Fintype.card κ
  let e := Fintype.equivFin κ
  obtain ⟨q,hq⟩ := array_all D (X := fun j : Fin l => fun i => W (e.symm j) ((c.d i).A y))
    (fun j i => c.alg_coeff hw hy (e.symm j) i)
  have hn : ¬SignQuery (array D m m w) (array D l m q) := by
    rw [← ha,hq]
    rintro ⟨z,hz⟩
    apply hh
    refine (a.hit W y).mpr ⟨z,fun j => ?_⟩
    simpa only [Equiv.symm_apply_apply] using hz (e j)
  obtain ⟨t,ht⟩ := U.complete m w l q a.M ha he hn
  refine ⟨l+q+t,fun b hb x hc hp => ?_⟩
  apply False.elim
  apply hc l (by omega) q (by omega) t (by omega) ht
  intro j
  exact ⟨_,(hw (e.symm j)).std,hp _,fun i => (congrFun (congrFun hq j) i).symm⟩

end Refutations
end Powers

#print axioms Powers.Refutations.allows
#print axioms Powers.Refutations.eventual_hit
end CubicMin.Machine
