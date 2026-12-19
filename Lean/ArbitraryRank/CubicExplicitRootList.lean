import CubicExplicitRootCode

/-! Every equation in the finite envelope has finitely many algebraic roots. Quantifier elimination tests whether a proposed list includes all of them. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Relation
open Fintype (card)


abbrev IndexSet (m b : ℕ) :=
  Σ d : Fin (m+1), Σ a : Fin (codeLimit d.val (coeffLimit m b)+1),
    Fin (3^b+1) × ↥((relationPoly d.val (series a.val)).rootSet ℝ*)

def entry {m b : ℕ} (i : IndexSet m b) := i.2.2.2.val / (i.2.2.1.val:ℝ*)

theorem entry_alg {m b : ℕ} (i : IndexSet m b) : Alg (entry i) := by
  have hr := (Polynomial.mem_rootSet.mp i.2.2.2.property).2
  have hi : IsIntegral ℤ i.2.2.2.val := ⟨_,Machine.Relation.monic ..,hr⟩
  have ha : IsIntegral ℚ i.2.2.2.val := hi.tower_top
  exact (alg_of_algebraic ha.isAlgebraic).div (Galois.Corresponds.nat _).alg

theorem list_exists (R : Dialect) (m b : ℕ) : ∃ v, FullList R m b v := by
  choose c hc using fun i : IndexSet m b => R.all _ (entry_alg i)
  obtain ⟨v,e,he⟩ := Powers.listing c
  refine ⟨v,?_⟩
  intro d hd a ha n hn y _ hy
  have hs : y 0 ∈ (relationPoly d (series a)).rootSet ℝ* := by
    apply Polynomial.mem_rootSet.mpr
    refine ⟨(Machine.Relation.monic ..).ne_zero,?_⟩
    simp only [Equation,Nat.cast_one,one_mul] at hy
    simp only [relationPoly,map_sub,map_pow,Polynomial.aeval_X,map_sum,map_mul,Polynomial.aeval_C,
      algebraMap_int_eq,Int.coe_castRingHom,sub_eq_zero,hy]
  let i : IndexSet m b := ⟨⟨d,Nat.lt_succ_of_le hd⟩,⟨a,Nat.lt_succ_of_le ha⟩,
    ⟨n,Nat.lt_succ_of_le hn⟩,⟨y 0,hs⟩⟩
  refine ⟨e.symm i,?_⟩
  rw [Powers.values,he,e.apply_symm_apply,hc]
  rfl

variable {R : Dialect} {A : Context} {c b m v d : A → ℕ}

theorem code_limit_program (R : Dialect) (hd : Knows A d) (hc : Knows A c) :
    Knows A (fun p => codeLimit (d p) (c p)) :=
  (Reads.family (v := fun p (_ : Fin (d p+1)) => Nat.pair (c p) (c p)) R hd.succ
    (fun j _ _ => j.known (hc.codePair hc))).map Computable.encode

theorem coeff_program (hm : Knows A m) (hb : Knows A b) :
    Knows A (fun p => coeffLimit (m p) (b p)) := by
  have h := (Reads.const 3).pow hb
  exact ((h.mul h).pow hm).mul ((Reads.const 2).pow hm)

theorem list_program (hm : Knows A m) (hb : Knows A b) (hv : Knows A v) :
    Says R A (fun p => FullList R (m p) (b p) (v p)) := by
  unfold FullList
  refine Says.through hm ?_
  intro B j u hu
  refine Says.through (code_limit_program R hu (j.known (coeff_program hm hb))) ?_
  intro C k a ha
  refine Says.through ((Reads.const 3).pow (k.known (j.known hb))) ?_
  intro E l n hn
  let t := j.thenDo (k.thenDo l)
  refine Says.allV (Shape.fin (Reads.const 1)) ?_
  intro F g y hy _
  have he : Expr R F (fun p => y p 0) := hy.get (i := fun _ => 0) (Reads.const 0)
  refine (equationProgram (Reads.const 1) (g.known (l.known (k.known hu)))
    (g.known (l.known ha)) he).imp ?_
  have hw := g.known (t.known hv)
  refine Says.any hw.first ?_
  intro G r i hi
  exact ((he.div (Expr.nat (g.known hn))).pull r).eq (Expr.lit ((r.known hw.second).field hi))

#print axioms list_exists
#print axioms list_program
end CubicMin.Explicit
