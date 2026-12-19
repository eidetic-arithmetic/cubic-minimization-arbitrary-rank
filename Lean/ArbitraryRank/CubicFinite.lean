import CubicExpression

/-! Uniform sums, products and quantification in an arbitrary finite input dimension. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {n : A → ℕ}

def Context.loop (n : A → ℕ) : Context :=
  ⟨Σ p : A, Fin (n p),extend A.data (index n),fun p => A.env p.1⟩

def previous (D : Dialect) (n : A → ℕ) : Pull D (Context.loop n) A :=
  ⟨Sigma.fst,parent (index n),id,Computable.id,fun _ _ => rfl⟩

theorem current (n : A → ℕ) : Knows (Context.loop n)
    (fun p : Σ p : A, Fin (n p) => p.2.val) := child (index n)

abbrev Idx {n : A → ℕ} (i : (p : A) → Fin (n p)) := Knows A (fun p => (i p).val)

theorem Reads.family {β : Type} [Primcodable β] {v : (p : A) → Fin (n p) → β}
    (D : Dialect) (hn : Knows A n)
    (h : ∀ {B : Context} (j : Pull D B A) (i : (p : B) → Fin (n (j p))), Idx i →
      Knows B (fun p => v (j p) (i p))) :
    Knows A (fun p => List.ofFn (v p)) :=
  .ofFn hn (h (previous D n) (fun p => p.2) (current n))

theorem Expr.sum {v : (p : A) → Fin (n p) → ℝ*} (hn : Knows A n)
    (h : ∀ {B : Context} (j : Pull D B A) (i : (p : B) → Fin (n (j p))), Idx i →
      Expr D B (fun p => v (j p) (i p))) :
    Expr D A (fun p => ∑ i, v p i) := by
  obtain ⟨F,hF,eF⟩ := h (previous D n) (fun p => p.2) (current n)
  let r (p : A) (i : ℕ) := if h : i < n p then v p ⟨i,h⟩ else 0
  let P (p : A) (i u : ℕ) := D.val u (A.env p) = ∑ j ∈ Finset.range i, r p j
  let T (p : A) (i u : ℕ) := D.val u (A.env p) = r p i
  have e : ∃ g : ℕ → ℕ, Computable g ∧ ∀ p, P p (n p) (g (A.data p)) := by
    refine fold (T := T) hn (Computable.const (D.nat 0)) hF D.cadd ?_ ?_ ?_
    · intro p
      simp [P,D.snat]
    · intro p i hi
      unfold T r
      simp only [hi,dite_true]
      exact eF ⟨p,i,hi⟩
    intro p i _ a b ha hb
    unfold P at *
    rw [D.sadd,ha,hb,Finset.sum_range_succ]
  obtain ⟨g,hg,he⟩ := e
  exact ⟨g,hg,fun p => (he p).trans (Finset.sum_fin_eq_sum_range _).symm⟩

theorem Expr.prod {v : (p : A) → Fin (n p) → ℝ*} (hn : Knows A n)
    (h : ∀ {B : Context} (j : Pull D B A) (i : (p : B) → Fin (n (j p))), Idx i →
      Expr D B (fun p => v (j p) (i p))) :
    Expr D A (fun p => ∏ i, v p i) := by
  obtain ⟨F,hF,eF⟩ := h (previous D n) (fun p => p.2) (current n)
  let r (p : A) (i : ℕ) := if h : i < n p then v p ⟨i,h⟩ else 1
  let P (p : A) (i u : ℕ) := D.val u (A.env p) = ∏ j ∈ Finset.range i, r p j
  let T (p : A) (i u : ℕ) := D.val u (A.env p) = r p i
  have e : ∃ g : ℕ → ℕ, Computable g ∧ ∀ p, P p (n p) (g (A.data p)) := by
    refine fold (T := T) hn (Computable.const (D.nat 1)) hF D.cmul ?_ ?_ ?_
    · intro p
      simp [P,D.snat]
    · intro p i hi
      unfold T r
      simp only [hi,dite_true]
      exact eF ⟨p,i,hi⟩
    intro p i _ a b ha hb
    unfold P at *
    rw [D.smul,ha,hb,Finset.prod_range_succ]
  obtain ⟨g,hg,he⟩ := e
  exact ⟨g,hg,fun p => (he p).trans (Finset.prod_fin_eq_prod_range _).symm⟩

theorem all_bit {ι : Type} (P : ι → Prop) (s : Finset ι) :
    (∏ i ∈ s, bit (P i)) = bit (∀ i ∈ s, P i) := by
  induction s using Finset.induction with
  | empty => simp [bit]
  | @insert i s hi ih => rw [Finset.prod_insert hi,ih,bit_and,Finset.forall_mem_insert]

theorem Says.each {P : (p : A) → Fin (n p) → Prop} (hn : Knows A n)
    (h : ∀ {B : Context} (j : Pull D B A) (i : (p : B) → Fin (n (j p))), Idx i →
      Says D B (fun p => P (j p) (i p))) :
    Says D A (fun p => ∀ i, P p i) :=
  Expr.congr (Expr.prod (v := fun p i => bit (P p i)) hn h)
    fun _ => by rw [all_bit];simp

theorem Says.any {P : (p : A) → Fin (n p) → Prop} (hn : Knows A n)
    (h : ∀ {B : Context} (j : Pull D B A) (i : (p : B) → Fin (n (j p))), Idx i →
      Says D B (fun p => P (j p) (i p))) :
    Says D A (fun p => ∃ i, P p i) :=
  (Says.each (P := fun p i => ¬P p i) hn
    (fun j i hi => (h j i hi).no)).no.congr fun _ => by simp

theorem Says.through {P : A → ℕ → Prop} (hn : Knows A n)
    (h : ∀ {B : Context} (j : Pull D B A) (i : B → ℕ), Knows B i →
      Says D B (fun p => P (j p) (i p))) :
    Says D A (fun p => ∀ i ≤ n p, P p i) := by
  refine (Says.each (P := fun p (i : Fin (n p+1)) => P p i.val)
      hn.succ (fun j i h' => h j _ h')).congr fun p => ?_
  exact ⟨fun ht i hi => ht ⟨i,Nat.lt_succ_of_le hi⟩, fun ht i => ht _ (Nat.le_of_lt_succ i.isLt)⟩

theorem Says.existsThrough {P : A → ℕ → Prop} (hn : Knows A n)
    (h : ∀ {B : Context} (j : Pull D B A) (i : B → ℕ), Knows B i →
      Says D B (fun p => P (j p) (i p))) :
    Says D A (fun p => ∃ i ≤ n p, P p i) := by
  refine (Says.through (P := fun p i => ¬P p i) hn
    (fun j i hi => (h j i hi).no)).no.congr fun _ => ?_
  simp

#print axioms Expr.sum
#print axioms Says.each
end CubicMin.Machine
