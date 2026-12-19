import CubicMarkedProgram

/-! Quantify full real matrices and linear forms using finite coordinate blocks. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {ι : A → Type} [∀ p, Fintype (ι p)]

theorem Says.exOp (s : Shape A ι) {P : (p : A) → Op (ι p) → Prop}
    (body : ∀ {B : Context} (j : Pull D B A) (g : (p : B) → Op (ι (j p))),
      Maps D (s.atP j) (s.atP j) g → Says D B (fun p => P (j p) (g p))) :
    Says D A (fun p => ∃ g, StdMap g ∧ P p g) := by
  refine (Says.exV (s.prod s) (P := fun p a => P p (lin a)) ?_).congr ?_
  · intro B j _ ha _
    exact body j _ (Maps.ofEntries ha)
  intro p
  constructor
  · exact fun ⟨_,ha,hh⟩ => ⟨_,ha.lin,hh⟩
  rintro ⟨g,hg,h⟩
  exact ⟨_,hg.mat,by rwa [lin_mat]⟩

def functional {κ : Type} [Fintype κ] (v : Space κ) : Form κ := ∑ i, v i • coord i

theorem functional_eval {κ : Type} [Fintype κ] (v x : Space κ) :
    functional v x = ∑ i, v i * x i := by
  simp [functional,LinearMap.sum_apply]

theorem Says.exForm (s : Shape A ι) {P : (p : A) → Form (ι p) → Prop}
    (body : ∀ {B : Context} (j : Pull D B A) (l : (p : B) → Form (ι (j p))),
      Forms D (s.atP j) l → Says D B (fun p => P (j p) (l p))) :
    Says D A (fun p => ∃ l, StdL l ∧ P p l) := by
  refine (Says.exV s (P := fun p a => P p (functional a)) ?_).congr ?_
  · intro B j a ha _
    refine body j (fun p => functional (a p)) ?_
    intro C r x hx
    simp only [functional_eval]
    refine ((s.atP j).atP r).sum ?_
    intro E t i hi
    exact ((ha.pull r) t i hi).mul (hx t i hi)
  intro p
  constructor
  · rintro ⟨v,hv,h⟩
    refine ⟨functional v,?_,h⟩
    intro x hx
    rw [functional_eval]
    exact Std.sum fun i _ => (hv i).mul (hx i)
  rintro ⟨l,hl,h⟩
  let v := fun i => l (unitV i)
  have he : functional v = l := by
    refine LinearMap.ext fun x => ?_
    rw [functional_eval,Form.expand]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact ⟨v,fun i => hl (unitV_std i),by rwa [he]⟩

theorem Says.exOpV {κ : A → Type} (s : Shape A ι) (t : Shape A κ)
    {P : (p : A) → Op (ι p) → Space (κ p) → Prop}
    (body : ∀ {B : Context} (j : Pull D B A) (g : (p : B) → Op (ι (j p)))
      (v : (p : B) → Space (κ (j p))), Maps D (s.atP j) (s.atP j) g →
      Vector D (t.atP j) v → Says D B (fun p => P (j p) (g p) (v p))) :
    Says D A (fun p => ∃ g v, StdMap g ∧ StdV v ∧ P p g v) := by
  refine (Says.exOp s (P := fun p g => ∃ v, StdV v ∧ P p g v) ?_).congr ?_
  · intro B j _ hg
    refine Says.exV (t.atP j) ?_
    intro C r _ hv _
    exact body (j.thenDo r) _ _ (hg.pull r) hv
  intro p
  exact ⟨fun ⟨g,hg,v,hv,e⟩ => ⟨g,v,hg,hv,e⟩,fun ⟨g,v,hg,hv,e⟩ => ⟨g,hg,v,hv,e⟩⟩

#print axioms Says.exForm
#print axioms Says.exOpV
end CubicMin.Machine
