import CubicCatalog

/-! Read every entry of a computed list, map it to further lists, and compile real tests on the entries. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {σ τ : A → Type} {d : (p : A) → ℕ → σ p} {e : (p : A) → ℕ → τ p}
  {P Q : (p : A) → σ p → Prop}

theorem Lists.spec {σ : Type} {d : ℕ → σ} {P : σ → Prop} {l : List ℕ} (h : Lists d P l) (x) :
    P x ↔ ∃ i, d (l.get i) = x := by
  rw [h x]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i,he⟩
  rintro ⟨i,he⟩
  exact ⟨_,List.get_mem _ i,he⟩

theorem Catalog.bind {R : (p : A) → σ p → τ p → Prop} (h : Catalog A d P) (D : Dialect)
    (body : ∀ {B : Context} (j : Pull D B A), (∀ p, A.env (j p) = B.env p) →
      ∀ i : B → ℕ, Knows B i → (∀ p, P (j p) (d (j p) (i p))) →
        Catalog B (fun p => e (j p)) (fun p => R (j p) (d (j p) (i p)))) :
    Catalog A e (fun p y => ∃ x, P p x ∧ R p x y) := by
  obtain ⟨l,hl,he⟩ := h
  refine (Catalog.over (decode := e) D (Shape.fin hl.length) (R := fun p i =>
    R p (d p ((l p).get i))) ?_).congr ?_
  · intro B j hj k hk
    exact body j hj _ (Reads.get (i := k) (j.known hl) hk)
      fun p => ((he (j p)).spec _).mpr ⟨k p,rfl⟩
  intro p y
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,((he p).spec _).mpr ⟨i,rfl⟩,hi⟩
  rintro ⟨x,hx,hr⟩
  obtain ⟨i,rfl⟩ := ((he p).spec _).mp hx
  exact ⟨i,hr⟩

theorem Catalog.all (h : Catalog A d P)
    (body : ∀ {B : Context} (j : Pull D B A) (i : B → ℕ), Knows B i →
      (∀ p, P (j p) (d (j p) (i p))) → Says D B (fun p => Q (j p) (d (j p) (i p)))) :
    Says D A (fun p => ∀ x, P p x → Q p x) := by
  obtain ⟨l,hl,he⟩ := h
  refine (Says.each hl.length (P := fun p i => Q p (d p ((l p).get i))) ?_).congr ?_
  · intro B j k hk
    exact body j _ (Reads.get (i := k) (j.known hl) hk)
      fun p => ((he (j p)).spec _).mpr ⟨k p,rfl⟩
  intro p
  constructor
  · intro hh x hx
    obtain ⟨i,rfl⟩ := ((he p).spec _).mp hx
    exact hh i
  exact fun hh i => hh _ (((he p).spec _).mpr ⟨i,rfl⟩)

theorem Catalog.any (h : Catalog A d P)
    (body : ∀ {B : Context} (j : Pull D B A) (i : B → ℕ), Knows B i →
      (∀ p, P (j p) (d (j p) (i p))) → Says D B (fun p => Q (j p) (d (j p) (i p)))) :
    Says D A (fun p => ∃ x, P p x ∧ Q p x) :=
  (h.all (Q := fun p x => ¬ Q p x) fun j i hi h' => (body j i hi h').no).no.congr
    fun _ => by simp

def scalar (D : Dialect) (A : Context) (p : A) (i : ℕ) := D.val i (A.env p)

theorem Expr.fromCode {i : B → ℕ} (j : Pull D B A) (hi : Knows B i) :
    Expr D B (fun p => scalar D A (j p) (i p)) := by
  obtain ⟨g,hg,eg⟩ := hi
  exact ⟨_,j.comp.comp hg,fun p => by rw [eg,j.spec];rfl⟩

theorem Expr.singleton {x : A → ℝ*} (h : Expr D A x) :
    Catalog A (scalar D A) (fun p y => y = x p) := by
  obtain ⟨g,hg,eg⟩ := h
  exact Catalog.single (i := fun p => g (A.data p)) ⟨g,hg,fun _ => rfl⟩ eg

theorem scalar_pull (j : Pull D B A) (hj : ∀ p, A.env (j p) = B.env p) :
    (fun p => scalar D A (j p)) = scalar D B := by
  funext p i
  unfold scalar
  rw [hj]

variable {ι : A → Type}

def tuple (D : Dialect) (s : Shape A ι) (p : A) (z : ℕ) : Space (ι p) :=
  fun i => scalar D A p (fieldAt z (s.key p i).val)

theorem Vector.fromCode {i : B → ℕ} (s : Shape A ι) (j : Pull D B A) (hi : Knows B i) :
    Vector D (s.atP j) (fun p => tuple D s (j p) (i p)) :=
  fun ⦃_⦄ r _ hr => Expr.fromCode (j.thenDo r) ((r.known hi).field hr)

theorem Vector.singleton {x : (p : A) → Space (ι p)} {s : Shape A ι} (h : Vector D s x) :
    Catalog A (tuple D s) (fun p y => y = x p) := by
  let j := previous D s.size
  let i (p : Context.loop s.size) := (s.key p.1).symm p.2
  have hi : (s.atP j).Slot i := (current s.size).congr fun p =>
    congrArg Fin.val ((s.key p.1).apply_symm_apply p.2).symm
  obtain ⟨f,hf,ef⟩ := h j _ hi
  let v (p : A) (r : Fin (s.size p)) := f ((Context.loop s.size).data ⟨p,r⟩)
  have hv : Knows A (fun p => arrayCode (v p)) :=
    (Reads.ofFn (v := v) s.known ⟨f,hf,fun _ => rfl⟩).map Computable.encode
  refine Catalog.single hv ?_
  intro p
  funext t
  rw [tuple,fieldAt_array]
  have h' : scalar D A p (v p (s.key p t)) = x p ((s.key p).symm (s.key p t)) :=
    ef ⟨p,s.key p t⟩
  rwa [Equiv.symm_apply_apply] at h'

theorem tuple_pull (s : Shape A ι) (j : Pull D B A) (hj : ∀ p, A.env (j p) = B.env p) :
    (fun p => tuple D s (j p)) = tuple D (s.atP j) := by
  funext p z i
  unfold tuple scalar
  rw [hj]
  rfl

#print axioms Catalog.bind
#print axioms Catalog.all
#print axioms Vector.singleton
end CubicMin.Machine
