import CubicQLists
import Mathlib.Basic.Real.Basic

/-! Representations by programs with arbitrary real parameters, and a bounded iteration rule. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
structure Zone where
  α : Type
  data : α → ℕ
  env : α → ℕ → ℝ

instance : CoeSort Zone Type := ⟨Zone.α⟩
variable {A B C : Zone}

variable {β : Type} [Primcodable β] {n : A → ℕ}

abbrev Seen (A : Zone) {β : Type} [Primcodable β] (v : A → β) := Reads A.data v

structure Wire (B A : Zone) where
  f : B → A
  data : Seen B fun p => A.data (f p)
  env : ∀ p, A.env (f p) = B.env p

instance : CoeFun (Wire B A) (fun _ => B → A) := ⟨Wire.f⟩

theorem Wire.see (j : Wire B A) {v : A → β} (h : Seen A v) :
    Seen B (fun p => v (j p)) := h.pull (a := j.f) j.data

def Wire.id (A : Zone) : Wire A A := ⟨_root_.id,Reads.input _,fun _ => rfl⟩

def Wire.next (j : Wire B A) (k : Wire C B) : Wire C A :=
  ⟨fun p => j (k p),k.see j.data,fun p => (j.env _).trans (k.env p)⟩

def Build (A : Zone) {β : Type} [Primcodable β] (P : A → β → Prop) : Prop :=
  ∃ v, Seen A v ∧ ∀ p, P p (v p)

theorem Build.program {P : A → β → Prop} (h : Build A P) :
    ∃ f, Computable f ∧ ∀ p, P p (f (A.data p)) := by
  obtain ⟨v,⟨f,hf,he⟩,h⟩ := h
  exact ⟨f,hf,fun p => (he p).symm ▸ h p⟩

def carry (n : A → ℕ) (P : A → ℕ → β → Prop) : Zone where
  α := {p : A × ℕ × β // p.2.1 < n p.1 ∧ P p.1 p.2.1 p.2.2}
  data p := Nat.pair (A.data p.val.1) (Nat.pair p.val.2.1 (Encodable.encode p.val.2.2))
  env p := A.env p.val.1

def prior (n : A → ℕ) (P : A → ℕ → β → Prop) : Wire (carry n P) A :=
  ⟨fun p => p.val.1,(Reads.input _).first.congr (fun _ => by simp [carry]),fun _ => rfl⟩

theorem Build.iterate {P : A → ℕ → β → Prop} (hn : Seen A n)
    (h₀ : Build A (fun p => P p 0))
    (step : ∀ {B : Zone} (j : Wire B A) (m : B → ℕ) (v : B → β), Seen B m → Seen B v →
      (∀ p, m p < n (j p)) → (∀ p, P (j p) (m p) (v p)) →
        Build B (fun p => P (j p) (m p+1))) :
    Build A (fun p => P p (n p)) := by
  obtain ⟨a,ha,ea⟩ := h₀.program
  let j := prior n P
  have hm : Seen (carry n P) (fun p => p.val.2.1) :=
    (Reads.input _).second.first.congr fun _ => by simp [carry]
  have hv : Seen (carry n P) (fun p => p.val.2.2) := by
    have h := (Reads.input (carry n P).data).second.second
    obtain ⟨F,hF,eF⟩ := h
    refine ⟨_,(Computable.decode.comp hF).option_getD (ha.comp (Computable.fst.comp Computable.unpair)),?_⟩
    intro p
    rw [eF]
    simp [carry]
  obtain ⟨f,hf,ef⟩ := (step j _ _ hm hv (fun p => p.2.1) (fun p => p.2.2)).program
  let go (x : ℕ) (y : ℕ × β) := f (Nat.pair x (Nat.pair y.1 (Encodable.encode y.2)))
  have hg : Computable₂ go := (hf.comp (Primrec₂.natPair.to_comp.comp Computable.fst
    (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.encode.comp (Computable.snd.comp Computable.snd))))).to₂
  obtain ⟨g,hg,eg⟩ := loop (P := P) hn ha hg ea
    (fun p i hi v hv => ef ⟨(p,i,v),hi,hv⟩)
  exact ⟨_,⟨g,hg,fun _ => rfl⟩,eg⟩

def withIndex (n : A → ℕ) : Zone where
  α := Σ p, Fin (n p)
  data := extend A.data (index n)
  env p := A.env p.1

def base (n : A → ℕ) : Wire (withIndex n) A :=
  ⟨Sigma.fst,parent (index n),fun _ => rfl⟩

theorem Build.each {P : A → ℕ → β → Prop} (hn : Seen A n)
    (body : ∀ {B : Zone} (j : Wire B A) (i : B → ℕ), Seen B i → (∀ p, i p < n (j p)) →
      Build B fun p => P (j p) (i p)) :
    Build A fun p (l : List β) => l.length = n p ∧
      ∀ (i : ℕ) (hi : i < l.length), P p i l[i] := by
  obtain ⟨v,hv,ev⟩ := body (base n) (fun p => p.2.val) (child (index n)) (fun p => p.2.isLt)
  refine ⟨_,Reads.ofFn (v := fun p i => v ⟨p,i⟩) hn hv,fun p => ⟨List.length_ofFn,?_⟩⟩
  intro i hi
  rw [List.getElem_ofFn]
  exact ev ⟨p,i,by simpa only [List.length_ofFn] using hi⟩


#print axioms Build.iterate
#print axioms Build.each
end CubicMin.Machine.QE
