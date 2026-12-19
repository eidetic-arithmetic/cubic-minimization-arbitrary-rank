import CubicQConvolution

/-! Sums, products and quantification over finite input lists. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Polynomial
variable {A B C : Zone}

variable {β : Type} [Primcodable β] [Inhabited β] {l : A → List β}

theorem Expr.listProd {f : A → β → ℝ} (hl : Seen A l)
    (body : ∀ {B : Zone} (j : Wire B A) (a : B → β), Seen B a →
      Expr B fun p => f (j p) (a p)) :
    Expr A (fun p => ((l p).map (f p)).prod) := by
  have hh : Expr A (fun p => (((l p).take (l p).length).map (f p)).prod) := by
    refine iterate (r := fun p n => (((l p).take n).map (f p)).prod) hl.length
      (one.congr fun _ => by simp) ?_
    intro B j i hi he hm
    have ha := (j.see hl).get (i := fun p => ⟨i p,he p⟩) hi
    refine (hm.mul (body j _ ha)).congr fun p => ?_
    rw [← List.take_concat_get' _ _ (he p),List.map_append,List.prod_append]
    simp
  exact hh.congr fun _ => by simp

theorem Expr.listSum {f : A → β → ℝ} (hl : Seen A l)
    (body : ∀ {B : Zone} (j : Wire B A) (a : B → β), Seen B a →
      Expr B fun p => f (j p) (a p)) :
    Expr A (fun p => ((l p).map (f p)).sum) := by
  have hh : Expr A (fun p => (((l p).take (l p).length).map (f p)).sum) := by
    refine iterate (r := fun p n => (((l p).take n).map (f p)).sum) hl.length
      (zero.congr fun _ => by simp) ?_
    intro B j i hi he hm
    have ha := (j.see hl).get (i := fun p => ⟨i p,he p⟩) hi
    refine (hm.add (body j _ ha)).congr fun p => ?_
    rw [← List.take_concat_get' _ _ (he p),List.map_append,List.sum_append]
    simp
  exact hh.congr fun _ => by simp

theorem Series.listProd {f : A → β → ℝ[X]} (hl : Seen A l)
    (body : ∀ {B : Zone} (j : Wire B A) (a : B → β), Seen B a →
      Series B fun p => f (j p) (a p)) :
    Series A (fun p => ((l p).map (f p)).prod) := by
  have hh : Series A (fun p => (((l p).take (l p).length).map (f p)).prod) := by
    refine iterate (r := fun p n => (((l p).take n).map (f p)).prod) hl.length
      (one.congr fun _ => by simp) ?_
    intro B j i hi he hm
    have ha := (j.see hl).get (i := fun p => ⟨i p,he p⟩) hi
    refine (hm.mul (body j _ ha)).congr fun p => ?_
    rw [← List.take_concat_get' _ _ (he p),List.map_append,List.prod_append]
    simp
  exact hh.congr fun _ => by simp

theorem Series.listSum {f : A → β → ℝ[X]} (hl : Seen A l)
    (body : ∀ {B : Zone} (j : Wire B A) (a : B → β), Seen B a →
      Series B fun p => f (j p) (a p)) :
    Series A (fun p => ((l p).map (f p)).sum) := by
  have hh : Series A (fun p => (((l p).take (l p).length).map (f p)).sum) := by
    refine iterate (r := fun p n => (((l p).take n).map (f p)).sum) hl.length
      (zero.congr fun _ => by simp) ?_
    intro B j i hi he hm
    have ha := (j.see hl).get (i := fun p => ⟨i p,he p⟩) hi
    refine (hm.add (body j _ ha)).congr fun p => ?_
    rw [← List.take_concat_get' _ _ (he p),List.map_append,List.sum_append]
    simp
  exact hh.congr fun _ => by simp

theorem Says.onList {P : A → β → Prop} (hl : Seen A l)
    (body : ∀ {B : Zone} (j : Wire B A) (a : B → β), Seen B a →
      Says B fun p => P (j p) (a p)) :
    Says A (fun p => ∀ a ∈ l p, P p a) := by
  refine (each (P := fun p i => P p (((l p)[i]?).getD default)) hl.length
    (fun j _ hi _ => body j _ ((j.see hl).atD hi _))).congr fun p => ?_
  rw [List.forall_mem_iff_getElem]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [List.getElem?_eq_getElem hi];rfl

theorem Says.anyList {P : A → β → Prop} (hl : Seen A l)
    (body : ∀ {B : Zone} (j : Wire B A) (a : B → β), Seen B a →
      Says B fun p => P (j p) (a p)) :
    Says A (fun p => ∃ a ∈ l p, P p a) :=
  (onList (P := fun p a => ¬ P p a) hl (fun j a ha => (body j a ha).no)).no.congr
    fun _ => by simp

#print axioms Series.listProd
#print axioms Expr.listSum
#print axioms Says.anyList
end CubicMin.Machine.QE
