import CubicExplicitCertificate
import CubicExplicitDictionary
import CubicProofGoal

/-! Uniformly compute a field envelope from coded bases and one row. The guard handles malformed inputs, so the procedure is total. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Relation Machine.Powers UnitEstimate Hyperreal
open Fintype (card)


variable {A : Context} {D : Dialect} {r b : A → ℕ}

theorem dict_program (q : Powers.Data D A) (hr : Knows A r) (hb : Knows A b) :
    Says D A (fun p => certifiedArray (dictionary (q.M p) (readRow D (q.m p) (r p))) (b p)) := by
  refine certified_program hb ?_
  intro B j u d a hu hd ha
  change Says D B (fun p => ∀ i : Fin (count (r (j p))), ∀ k,
    Equation (u p) (d p) (series (a p)) (dictionary (q.M (j p)) (readRow D (q.m (j p)) (r (j p))) i k))
  refine Says.each (j.known hr.first) ?_
  intro C l i hi
  let t := j.thenDo l
  have ht := ((t.known hr.second).field hi)
  have h₀ := equationProgram (l.known hu) (l.known hd) (l.known ha) (Expr.lit (D := D) ht.first)
  have hw := (q.pull t).weight ht.second
  have hs : Says D C (fun p => ∀ k : Fin (q.m (t p)),
      Equation (u (l p)) (d (l p)) (series (a (l p)))
        (weights (q.M (t p)) (linear (q.m (t p)) (exponent (r (t p)) (i p))) k)) := by
    refine Says.each (t.known q.hm) ?_
    intro E g k hk
    exact equationProgram (g.known (l.known hu)) (g.known (l.known hd)) (g.known (l.known ha))
      (hw g k hk)
  refine (h₀.both hs).congr fun p => ⟨fun h k => ?_,fun h => ⟨h none,fun k => h (some k)⟩⟩
  cases k with
  | none => exact h.1
  | some k => exact h.2 k

abbrev Request := ℕ × ℕ × ℕ

def found (D : Dialect) (p : Request) (b : ℕ) :=
  positiveBases D p.1 p.2.1 →
  certifiedArray (dictionary (baseMap D p.1 p.2.1) (readRow D p.1 p.2.2)) b

theorem lookup_table (D : Dialect) :
    ∃ f : Request → ℕ, Computable f ∧ ∀ p, found D p (f p) := by
  refine find_table (P := found D) (R := D) ?_ ?_
  · have h := know_id (Request × ℕ)
    unfold found
    refine (positiveProgram D h.fst.fst h.fst.snd.fst).guarded ?_
    intro B j hp
    let q : Powers.Data D B := ⟨_,_,j.known h.fst.fst,j.known h.fst.snd.fst,
      fun p => baseMap D (j p).1.1 (j p).1.2.1,fun p => base_display (hp p),
      fun p => base_entries (hp p)⟩
    exact dict_program q (j.known h.fst.snd.snd) (j.known h.snd)
  intro p
  by_cases hp : positiveBases D p.1 p.2.1
  · obtain ⟨n,hn⟩ := certified_eventually (dict_alg (base_entries hp) (readRow D p.1 p.2.2))
    exact ⟨n,fun _ => hn n le_rfl⟩
  exact ⟨0,fun h => (hp h).elim⟩

theorem display_eq {m a : ℕ} {M : Op (Fin m)} (h : Displays (array D m m a) M) :
    positiveBases D m a ∧ M = baseMap D m a := by
  have hp : positiveBases D m a := fun i j => (h i j) ▸ exponential_pos _
  have he (j) : M (unitV j) = baseMap D m a (unitV j) := funext fun i =>
    exponential_strict.injective ((h i j).trans ((base_display hp) i j).symm)
  refine ⟨hp,LinearMap.ext fun x => ?_⟩
  rw [← unitV_sum x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,he]

#print axioms lookup_table
#print axioms display_eq
end CubicMin.Explicit
