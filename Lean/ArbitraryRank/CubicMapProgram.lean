import CubicCatalogRead

/-! Compile maps in coordinate bases, including composition and universal linear identities. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {ι κ η : A → Type} {s : Shape A ι} {t : Shape A κ} {u : Shape A η}

def Maps (D : Dialect) [∀ p, Fintype (ι p)] (s : Shape A ι) (t : Shape A κ)
    (f : (p : A) → MapV (ι p) (κ p)) := Vector D (t.prod s) (fun p => mat (f p))

variable [∀ p, Fintype (ι p)] {f g : (p : A) → MapV (ι p) (κ p)}

namespace Maps

theorem pull (h : Maps D s t f) (j : Pull D B A) :
    Maps D (s.atP j) (t.atP j) (fun p => f (j p)) := Vector.pull h j

theorem slots (h : Maps D s t f) :
    Vector D (t.prod s) (fun p => mat (f p)) := h

theorem ofEntries {X : (p : A) → Entries (ι p) (κ p)} (h : Vector D (t.prod s) X) :
    Maps D s t (fun p => lin (X p)) := h.cong fun _ => (mat_lin _).symm

theorem apply (h : Maps D s t f) {v : (p : A) → Space (ι p)} (hv : Vector D s v) :
    Vector D t (fun p => f p (v p)) :=
  (h.slots.apply hv).cong fun _ => by rw [lin_mat]

theorem cong (h : Maps D s t f) (he : ∀ p, f p = g p) : Maps D s t g := funext he ▸ h

theorem eq (h : Maps D s t f) (hg : Maps D s t g) : Says D A (fun p => f p = g p) :=
  (h.slots.eq hg.slots).congr fun _ => ⟨fun e => by simpa using congrArg lin e,congrArg mat⟩

theorem add (h : Maps D s t f) (hg : Maps D s t g) :
    Maps D s t (fun p => f p + g p) := h.slots.add hg.slots

theorem sub (h : Maps D s t f) (hg : Maps D s t g) :
    Maps D s t (fun p => f p - g p) := h.slots.sub hg.slots

theorem smul {a : A → ℝ*} (h : Maps D s t f) (ha : Expr D A a) :
    Maps D s t (fun p => a p • f p) := h.slots.smul ha

theorem zero : Maps D s t (fun _ => 0) := Vector.zero

theorem identity : Maps D s s (fun _ => LinearMap.id) := by
  intro B j x hx
  change ((s.atP j).prod (s.atP j)).Slot x at hx
  exact (Vector.unit (s := s.atP j) (D := D) hx.right).get hx.left

theorem fromColumns (h : ∀ {B : Context} (j : Pull D B A) (i : (p : B) → ι (j p)),
    (s.atP j).Slot i → Vector D (t.atP j) (fun p => f (j p) (unitV (i p)))) :
    Maps D s t f := by
  intro B j x hi
  change ((t.atP j).prod (s.atP j)).Slot x at hi
  exact (h j _ hi.right).get hi.left

theorem comp [∀ p, Fintype (κ p)] {a : (p : A) → MapV (κ p) (η p)}
    (h : Maps D t u a) (hf : Maps D s t f) :
    Maps D s u (fun p => (a p).comp (f p)) :=
  fromColumns fun j _ hi => (h.pull j).apply ((hf.pull j).apply (Vector.unit hi))

theorem boxIntegral {b : A → ℕ} (h : Maps D s t f) (hb : Knows A b) :
    Says D A (fun p => ZedV (mat (f p)) ∧ Box (b p) (mat (f p))) :=
  h.slots.zbox hb

end Maps

def operator (D : Dialect) (s : Shape A ι) (p : A) (i : ℕ) :=
  lin (tuple D (s.prod s) p i)

theorem Maps.singleton {f : (p : A) → Op (ι p)} (h : Maps D s s f) :
    Catalog A (operator D s) (fun p x => x = f p) := by
  obtain ⟨l,hl,he⟩ := h.slots.singleton
  refine ⟨l,hl,fun p x => ?_⟩
  constructor
  · rintro rfl
    obtain ⟨i,hi,h'⟩ := (he p _).mp rfl
    exact ⟨i,hi,by rw [operator,h',lin_mat]⟩
  rintro ⟨i,hi,rfl⟩
  rw [operator,(he p _).mpr ⟨i,hi,rfl⟩,lin_mat]

theorem Maps.fromCode (s : Shape A ι) {i : B → ℕ} (j : Pull D B A) (hi : Knows B i) :
    Maps D (s.atP j) (s.atP j) (fun p => operator D s (j p) (i p)) :=
  Maps.ofEntries (Vector.fromCode (s.prod s) j hi)

theorem operator_pull (s : Shape A ι) (j : Pull D B A) (hj : ∀ p, A.env (j p) = B.env p) :
    (fun p => operator D s (j p)) = operator D (s.atP j) := by
  funext p i
  exact congrArg lin (congrFun (congrFun (tuple_pull (s.prod s) j hj) p) i)

#print axioms Maps.comp
#print axioms Maps.singleton
end CubicMin.Machine
