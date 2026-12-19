import CubicCoordinates

/-! Computable finite lists with semantic entries. Loop invariants may quantify over real parameters. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {β : Type} [Primcodable β] {n : A → ℕ}

def Builds (A : Context) (P : A → β → Prop) : Prop :=
  ∃ f, Knows A f ∧ ∀ p, P p (f p)

theorem Builds.program {P : A → β → Prop} (h : Builds A P) :
    ∃ f, Computable f ∧ ∀ p : A, P p (f (A.data p)) := by
  obtain ⟨_,⟨f,hf,he⟩,hp⟩ := h
  exact ⟨f,hf,fun p => (he p).symm ▸ hp p⟩

def Context.carry (P : A → ℕ → β → Prop) : Context where
  α := {p : A × ℕ × β // P p.1 p.2.1 p.2.2}
  data p := Nat.pair (A.data p.val.1) (Nat.pair p.val.2.1 (Encodable.encode p.val.2.2))
  env p := A.env p.val.1

def forgetState (D : Dialect) (P : A → ℕ → β → Prop) : Pull D (Context.carry P) A :=
  ⟨fun p => p.val.1,(Reads.input _).first.congr (fun _ => by simp [Context.carry]),
    id,Computable.id,fun _ _ => rfl⟩

theorem Builds.repeat {P : A → ℕ → β → Prop} (D : Dialect) (hn : Knows A n)
    (h₀ : Builds A (fun p => P p 0))
    (step : ∀ {B : Context} (j : Pull D B A), (∀ p, A.env (j p) = B.env p) →
      ∀ (m : B → ℕ) (v : B → β), Knows B m → Knows B v → (∀ p, P (j p) (m p) (v p)) →
        Builds B (fun p => P (j p) (m p+1))) :
    Builds A (fun p => P p (n p)) := by
  obtain ⟨a,ha,ea⟩ := h₀.program
  let j := forgetState D P
  have hm : Knows (Context.carry P) (fun p => p.val.2.1) :=
    (Reads.input _).second.first.congr fun _ => by simp [Context.carry]
  have hv : Knows (Context.carry P) (fun p => p.val.2.2) := by
    have h := (Reads.input (Context.carry P).data).second.second
    obtain ⟨F,hF,eF⟩ := h
    refine ⟨_,(Computable.decode.comp hF).option_getD (ha.comp (Computable.fst.comp Computable.unpair)),?_⟩
    intro p
    rw [eF]
    simp [Context.carry]
  obtain ⟨f,hf,ef⟩ := (step j (fun _ => rfl) _ _ hm hv fun p => p.2).program
  let go (x : ℕ) (y : ℕ × β) := f (Nat.pair x (Nat.pair y.1 (Encodable.encode y.2)))
  have hg : Computable₂ go := (hf.comp (Primrec₂.natPair.to_comp.comp Computable.fst
    (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.encode.comp (Computable.snd.comp Computable.snd))))).to₂
  obtain ⟨g,hg,eg⟩ := loop (P := P) hn ha hg ea
    (fun p i _ v hv => ef ⟨(p,i,v),hv⟩)
  exact ⟨_,⟨g,hg,fun _ => rfl⟩,eg⟩

variable {σ : A → Type} {decode : (p : A) → ℕ → σ p} {P Q : (p : A) → σ p → Prop}

def Lists {σ : Type} (d : ℕ → σ) (r : σ → Prop) (l : List ℕ) : Prop :=
  ∀ x, r x ↔ ∃ i ∈ l, d i = x

def Catalog (A : Context) {σ : A → Type} (d : (p : A) → ℕ → σ p)
    (P : (p : A) → σ p → Prop) : Prop := Builds A fun p => Lists (d p) (P p)

namespace Catalog

theorem pull (h : Catalog A decode P) (j : Pull D B A) :
    Catalog B (fun p => decode (j p)) (fun p => P (j p)) := by
  obtain ⟨l,hl,he⟩ := h
  exact ⟨_,j.known hl,fun p => he (j p)⟩

theorem congr (h : Catalog A decode P) (he : ∀ p x, P p x ↔ Q p x) :
    Catalog A decode Q := (show P = Q from funext fun p => funext fun x => propext (he p x)) ▸ h

theorem single {x : ∀ p, σ p} {i : A → ℕ} (hi : Knows A i)
    (he : ∀ p, decode p (i p) = x p) : Catalog A decode (fun p y => y = x p) := by
  refine ⟨_,(Reads.const ([] : List ℕ)).zip hi Computable.list_concat,fun p y => ?_⟩
  simp [he,eq_comm]

theorem union (h : Catalog A decode P) (g : Catalog A decode Q) :
    Catalog A decode (fun p x => P p x ∨ Q p x) := by
  obtain ⟨_,hl,el⟩ := h
  obtain ⟨_,hr,er⟩ := g
  refine ⟨_,hl.zip hr Computable.list_append,fun p x => ?_⟩
  simp only [el p x,er p x,List.mem_append]
  grind

theorem over (D : Dialect) {ι : A → Type} (s : Shape A ι)
    {R : (p : A) → ι p → σ p → Prop}
    (body : ∀ {B : Context} (j : Pull D B A), (∀ p, A.env (j p) = B.env p) →
      ∀ (i : (p : B) → ι (j p)), (s.atP j).Slot i →
        Catalog B (fun p => decode (j p)) (fun p => R (j p) (i p))) :
    Catalog A decode (fun p x => ∃ i, R p i x) := by
  let j := previous D s.size
  let i (p : Context.loop s.size) := (s.key p.1).symm p.2
  have hi : (s.atP j).Slot i := (current s.size).congr fun p =>
    congrArg Fin.val ((s.key p.1).apply_symm_apply p.2).symm
  obtain ⟨f,hf,ef⟩ := body j (fun _ => rfl) i hi
  let v (p : A) (r : Fin (s.size p)) := f ⟨p,r⟩
  refine ⟨_,(Reads.ofFn (v := v) s.known hf).map Primrec.list_flatten.to_comp,fun p x => ?_⟩
  simp only [List.mem_flatten,List.mem_ofFn]
  constructor
  · rintro ⟨t,ht⟩
    have hh : Lists (decode p) (R p t) (v p (s.key p t)) := by
      have ha : Lists (decode p) (R p ((s.key p).symm (s.key p t))) (v p (s.key p t)) :=
        ef ⟨p,s.key p t⟩
      rwa [Equiv.symm_apply_apply] at ha
    obtain ⟨a,ha,he⟩ := (hh x).mp ht
    exact ⟨a,⟨_,⟨_,rfl⟩,ha⟩,he⟩
  rintro ⟨a,⟨_,⟨t,rfl⟩,ha⟩,he⟩
  exact ⟨(s.key p).symm t,(ef ⟨p,t⟩ x).mpr ⟨a,ha,he⟩⟩

theorem iterate (D : Dialect) {R : (p : A) → ℕ → σ p → Prop} (hn : Knows A n)
    (init : Catalog A decode (fun p => R p 0))
    (step : ∀ {B : Context} (j : Pull D B A), (∀ p, A.env (j p) = B.env p) →
      ∀ m : B → ℕ, Knows B m → Catalog B (fun p => decode (j p)) (fun p => R (j p) (m p)) →
        Catalog B (fun p => decode (j p)) (fun p => R (j p) (m p+1))) :
    Catalog A decode (fun p => R p (n p)) :=
  Builds.repeat (P := fun p k => Lists (decode p) (R p k)) D hn init
    fun j he m _ hm hv hv' => step j he m hm ⟨_,hv,hv'⟩

end Catalog

#print axioms Builds.repeat
#print axioms Catalog.over
#print axioms Catalog.iterate
end CubicMin.Machine
