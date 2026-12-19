import CubicExplicitCompute

/-! Search for one monic equation covering a whole array. This test has no logarithms and is eventually true for any algebraic array. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Relation
open Fintype (card)


def certifiedArray {ι κ : Type} (x : κ → ι → ℝ*) (B : ℕ) :=
  ∃ u ≤ B, ∃ d ≤ B, ∃ a ≤ B, 0 < u ∧ mass d (series a) ≤ B ∧
    ∀ j i, Equation u d (series a) (x j i)

theorem certifiedArray.get {ι κ : Type} {x : κ → ι → ℝ*} {B : ℕ} (h : certifiedArray x B) :
    ∃ u d f, Certified B u d f ∧ ∀ j i, Equation u d f (x j i) := by
  obtain ⟨u,hu,d,hd,a,-,hp,hs,he⟩ := h
  exact ⟨u,d,series a,⟨hp,hu,hd,hs⟩,he⟩

theorem certified_eventually {ι κ : Type} [Fintype ι] [Fintype κ] {x : κ → ι → ℝ*}
    (hx : ∀ j i, Alg (x j i)) : ∃ c, ∀ B ≥ c, certifiedArray x B := by
  obtain ⟨u,d,hp,f,hf⟩ := Machine.Relation.data hx
  let a := arrayCode (fun j : Fin (d+1) => signedCode (f j))
  have he (i : ℕ) (hi : i ∈ Finset.range (d+1)) : series a i = f i := by
    let j : Fin (d+1) := ⟨i,Finset.mem_range.mp hi⟩
    change series a j.val = f j.val
    simp [series,a]
  refine ⟨u + d + a + mass d (series a),fun B hb =>
    ⟨u,by omega,d,by omega,a,by omega,hp,by omega,?_⟩⟩
  intro j i
  exact (hf j i).trans (Finset.sum_congr rfl fun k hk => by rw [he k hk])

theorem certified_program {D : Dialect} {A : Context} {b : A → ℕ}
    {ι κ : A → Type} {x : (p : A) → κ p → ι p → ℝ*}
    (hb : Knows A b)
    (h : ∀ {B : Context} (j : Pull D B A) (u d a : B → ℕ), Knows B u → Knows B d → Knows B a →
      Says D B (fun p => ∀ l i, Equation (u p) (d p) (series (a p)) (x (j p) l i))) :
    Says D A (fun p => certifiedArray (x p) (b p)) := by
  unfold certifiedArray
  refine Says.existsThrough hb ?_
  intro B j u hu
  refine Says.existsThrough (j.known hb) ?_
  intro C k d hd
  let t := j.thenDo k
  refine Says.existsThrough (t.known hb) ?_
  intro E l a ha
  let r := t.thenDo l
  have hu' := l.known (k.known hu)
  have hd' := l.known hd
  have hp := (Expr.nat (D := D) hu').pos
  have hl := (massProgram (D := D) hd' ha).le (Expr.nat (r.known hb))
  refine (hp.both (hl.both (h r _ _ _ hu' hd' ha))).congr fun p => ?_
  simp only [Nat.cast_pos,Nat.cast_le]
  rfl

#print axioms certified_eventually
#print axioms certified_program
end CubicMin.Explicit
