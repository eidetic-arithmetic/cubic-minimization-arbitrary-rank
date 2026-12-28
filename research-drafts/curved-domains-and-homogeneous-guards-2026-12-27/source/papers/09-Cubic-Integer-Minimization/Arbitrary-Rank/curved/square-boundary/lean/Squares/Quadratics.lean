import Squares.Model
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.EquivFin

/-!
# Compilation into linear equations on the product table

The auxiliary variables for an arithmetic circuit and the original
coordinates are disjoint finite types. The inputs never depend on an
enumeration of the auxiliaries. Each displayed construction is finite.
-/

namespace Squares

inductive Quad {I : Type} : ((I → ℤ) → ℤ) → Prop
  | const (c : ℤ) : Quad (fun _ => c)
  | atom (i : I) : Quad (fun x => x i)
  | pair (i j : I) : Quad (fun x => x i * x j)
  | add {f g} (hf : Quad f) (hg : Quad g) : Quad (fun x => f x + g x)
  | sub {f g} (hf : Quad f) (hg : Quad g) : Quad (fun x => f x - g x)

variable {I J : Type} {f g : (I → ℤ) → ℤ}

theorem Quad.rename (hf : Quad f) (p : I → J) : Quad (fun x => f (x ∘ p)) := by
  induction hf with
  | const c => exact .const c
  | atom i => exact .atom (p i)
  | pair i j => exact .pair (p i) (p j)
  | add _ _ h k => exact .add h k
  | sub _ _ h k => exact .sub h k

theorem Quad.coefficients {d : ℕ} {f : (Fin d → ℤ) → ℤ} (hf : Quad f) :
    ∃ c : Entry d → ℤ, ∀ x, (∑ i, c i * entries x i) = f x := by
  induction hf with
  | const c =>
    refine ⟨fun i => if i = .one then c else 0, fun x => ?_⟩
    simp [ite_mul, entries]
  | atom i =>
    refine ⟨fun j => if j = .digit i then 1 else 0, fun x => ?_⟩
    simp [ite_mul, entries]
  | pair i j =>
    refine ⟨fun k => if k = .prod i j then 1 else 0, fun x => ?_⟩
    simp [ite_mul, entries]
  | add _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    exact ⟨fun i => a i+b i, fun x => by simp [add_mul, Finset.sum_add_distrib, ha, hb]⟩
  | sub _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    exact ⟨fun i => a i-b i, fun x => by simp [sub_mul, Finset.sum_sub_distrib, ha, hb]⟩

theorem makeCircuit [Fintype I] [Fintype J] (i i' : I) (hne : i ≠ i')
    (g : J → (I → ℤ) → ℤ) (hg : ∀ t, Quad (g t)) :
    ∃ d e, 2 ≤ d ∧ ∃ C : Circuit d e, ∀ n : ℤ,
      C.Accepts n ↔ ∃ x, x i = n ∧ ∀ j, g j x = 0 := by
  classical
  let u := Fintype.equivFin I
  let v := Fintype.equivFin J
  have hI : 2 ≤ Fintype.card I :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨i,i',hne⟩⟩
  choose c hc using fun j => ((hg (v.symm j)).rename u).coefficients
  let C : Circuit (Fintype.card I) (Fintype.card J) := ⟨u i,c⟩
  refine ⟨_,_,hI,C,fun n => ?_⟩
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a ∘ u,ha,fun j => ?_⟩
    have h0 := (hc (v j) a).symm.trans (h (v j))
    simpa using h0
  · rintro ⟨x,hi,h⟩
    refine ⟨x ∘ u.symm, by simp [C,hi], fun j => ?_⟩
    exact (hc j (x ∘ u.symm)).trans (by simpa [Function.comp_def] using h (v.symm j))

/-- An output is specified by a finite system of simultaneous quadratics,
with all original variables left free. -/
def Built (f : (I → ℤ) → ℤ) : Prop :=
  ∃ (A E : Type), Finite A ∧ Finite E ∧ ∃ (o : A) (p : E → (I ⊕ A → ℤ) → ℤ),
    (∀ j, Quad (p j)) ∧ ∀ x y, f x = y ↔
      ∃ w : A → ℤ, w o = y ∧ ∀ j, p j (Sum.elim x w) = 0

theorem Quad.built (hf : Quad f) : Built f := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, (),
    fun _ z => z (.inr ()) - f (z ∘ Sum.inl),
    fun _ => .sub (.atom _) (hf.rename _), ?_⟩
  intro x y
  constructor
  · intro h
    exact ⟨fun _ => y,rfl,fun _ => sub_eq_zero.mpr h.symm⟩
  · rintro ⟨w,hy,hw⟩
    exact (sub_eq_zero.mp (hw ())).symm.trans hy

private def put {A B : Type} (v : A → ℤ) (w : B → ℤ) (y : ℤ) : Option (A ⊕ B) → ℤ
  | none => y
  | some (.inl i) => v i
  | some (.inr i) => w i

private theorem restrict {A B : Type} (x : I → ℤ) (w : B → ℤ) (p : A → B) :
    Sum.elim x w ∘ Sum.map (id : I → I) p = Sum.elim x (w ∘ p) := by
  funext i
  cases i <;> rfl

theorem Built.binary (hf : Built f) (hg : Built g) (op : ℤ → ℤ → ℤ)
    (hop : ∀ {A : Type} (i j : A), Quad (fun x => op (x i) (x j))) :
    Built (fun x => op (f x) (g x)) := by
  obtain ⟨A,E,hA,hE,a,p,hp,fp⟩ := hf
  obtain ⟨B,F,hB,hF,b,q,hq,gq⟩ := hg
  let instA := Fintype.ofFinite A
  let instB := Fintype.ofFinite B
  let instE := Fintype.ofFinite E
  let instF := Fintype.ofFinite F
  let l : A → Option (A ⊕ B) := fun i => some (.inl i)
  let r : B → Option (A ⊕ B) := fun i => some (.inr i)
  let u : I ⊕ A → I ⊕ Option (A ⊕ B) := Sum.map id l
  let v : I ⊕ B → I ⊕ Option (A ⊕ B) := Sum.map id r
  let test : Option (E ⊕ F) → (I ⊕ Option (A ⊕ B) → ℤ) → ℤ
    | none, z => z (.inr none) - op (z (.inr (l a))) (z (.inr (r b)))
    | some (.inl i), z => p i (z ∘ u)
    | some (.inr i), z => q i (z ∘ v)
  refine ⟨_,_,inferInstance,inferInstance,none,test,?_,?_⟩
  · rintro (_|(_|_))
    · exact .sub (.atom _) (hop _ _)
    · exact (hp _).rename u
    · exact (hq _).rename v
  · intro x y
    constructor
    · intro hy
      obtain ⟨a',ha,ha'⟩ := (fp x _).mp rfl
      obtain ⟨b',hb,hb'⟩ := (gq x _).mp rfl
      refine ⟨put a' b' y,rfl,?_⟩
      rintro (_|(i|i))
      · change y - op (a' a) (b' b) = 0
        change op (f x) (g x) = y at hy
        rw [ha,hb,hy,sub_self]
      · change p i (Sum.elim x (put a' b' y) ∘ Sum.map id l) = 0
        rw [restrict]
        exact ha' i
      · change q i (Sum.elim x (put a' b' y) ∘ Sum.map id r) = 0
        rw [restrict]
        exact hb' i
    · rintro ⟨w,hy,hw⟩
      have ha : f x = w (l a) := by
        refine (fp x _).mpr ⟨w ∘ l,rfl,?_⟩
        rw [← restrict]
        exact fun i => hw (some (.inl i))
      have hb : g x = w (r b) := by
        refine (gq x _).mpr ⟨w ∘ r,rfl,?_⟩
        rw [← restrict]
        exact fun i => hw (some (.inr i))
      have h0 : w none - op (w (l a)) (w (r b)) = 0 := hw none
      change op (f x) (g x) = y
      rw [ha,hb,← sub_eq_zero.mp h0,hy]

theorem built_polynomial (p : MvPolynomial I ℤ) :
    Built (fun x => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact (Quad.const _).built
  | add p q hp hq =>
    simp only [map_add]
    exact hp.binary hq (· + ·) (fun i j => .add (.atom i) (.atom j))
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.binary (Quad.atom i).built (· * ·) (fun i j => .pair i j)

end Squares
