import Mathlib.Computability.RE

/-!
Uniform computation on presentations. A context may contain arbitrary
semantic data. The program only receives its natural number input.
The same program must work at every point, including all points with
the same input. Totality is required even away from the specified codes.
-/

set_option autoImplicit false
namespace CubicMin.Machine

variable {α β γ δ : Type} [Primcodable β] [Primcodable γ] [Primcodable δ]

def Reads (c : α → ℕ) (f : α → β) : Prop :=
  ∃ g : ℕ → β, Computable g ∧ ∀ p, g (c p) = f p

variable {c : α → ℕ} {f : α → β} {g : α → γ}

theorem Reads.input (c : α → ℕ) : Reads c c := ⟨id, Computable.id, fun _ => rfl⟩

theorem Reads.const (x : β) : Reads c (fun _ => x) :=
  ⟨_, Computable.const x, fun _ => rfl⟩

theorem Reads.map {u : β → γ} (hf : Reads c f) (hu : Computable u) :
    Reads c (fun p => u (f p)) := by
  obtain ⟨F,hF,eF⟩ := hf
  exact ⟨_, hu.comp hF, fun p => congrArg u (eF p)⟩

theorem Reads.zip {u : β → γ → δ} (hf : Reads c f) (hg : Reads c g) (hu : Computable₂ u) :
    Reads c (fun p => u (f p) (g p)) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨_, hu.comp hF hG, fun p => ?_⟩
  rw [eF,eG]

theorem Reads.congr {h : α → β} (hf : Reads c f) (he : ∀ p, f p = h p) :
    Reads c h := funext he ▸ hf

theorem Reads.pull {σ : Type} {d : σ → ℕ} {a : σ → α} (hf : Reads c f)
    (ha : Reads d (fun p => c (a p))) : Reads d (fun p => f (a p)) := by
  obtain ⟨F,hF,eF⟩ := hf
  exact (ha.map hF).congr (fun p => eF (a p))

theorem Reads.pair (hf : Reads c f) (hg : Reads c g) : Reads c (fun p => (f p, g p)) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨_, hF.pair hG, fun p => ?_⟩
  rw [eF,eG]

theorem Reads.fst {v : α → β × γ} (h : Reads c v) : Reads c (fun p => (v p).1) :=
  h.map Computable.fst

theorem Reads.snd {v : α → β × γ} (h : Reads c v) : Reads c (fun p => (v p).2) :=
  h.map Computable.snd

theorem Reads.length {v : α → List β} (h : Reads c v) :
    Reads c (fun p => (v p).length) := h.map Computable.list_length

theorem Reads.atD {v : α → List β} {n : α → ℕ} (h : Reads c v) (hn : Reads c n) (b : β) :
    Reads c (fun p => ((v p)[n p]?).getD b) := by
  obtain ⟨F,hF,eF⟩ := h.zip hn Computable.list_getElem?
  exact ⟨_,hF.option_getD (Computable.const b),fun p => congrArg (·.getD b) (eF p)⟩

theorem Reads.ite {e : α → Bool} {v w : α → β} (h : Reads c e)
    (hv : Reads c v) (hw : Reads c w) :
    Reads c (fun p => bif e p then v p else w p) := by
  obtain ⟨E,hE,eE⟩ := h
  obtain ⟨F,hF,eF⟩ := hv
  obtain ⟨G,hG,eG⟩ := hw
  refine ⟨_,hE.cond hF hG,fun p => ?_⟩
  rw [eE,eF,eG]

variable {n m : α → ℕ}

theorem Reads.add (h : Reads c n) (hm : Reads c m) :
    Reads c (fun p => n p + m p) := h.zip hm Primrec.nat_add.to_comp

theorem Reads.sub (h : Reads c n) (hm : Reads c m) :
    Reads c (fun p => n p - m p) := h.zip hm Primrec.nat_sub.to_comp

theorem Reads.mul (h : Reads c n) (hm : Reads c m) :
    Reads c (fun p => n p * m p) := h.zip hm Primrec.nat_mul.to_comp

theorem Reads.succ (h : Reads c n) : Reads c (fun p => n p + 1) := h.map Computable.succ

theorem Reads.codePair (h : Reads c n) (hm : Reads c m) :
    Reads c (fun p => Nat.pair (n p) (m p)) :=
  ((h.pair hm).map Computable.encode).congr fun _ => by simp

theorem Reads.first (h : Reads c n) :
    Reads c (fun p => (n p).unpair.1) := (h.map Computable.unpair).fst

theorem Reads.second (h : Reads c n) :
    Reads c (fun p => (n p).unpair.2) := (h.map Computable.unpair).snd

theorem Reads.testEq (h : Reads c n) (hm : Reads c m) :
    Reads c (fun p => n p == m p) :=
  h.zip hm Primrec.beq.to_comp

theorem Reads.testLe (h : Reads c n) (hm : Reads c m) :
    Reads c (fun p => decide (n p ≤ m p)) :=
  (h.pair hm).map Primrec.nat_le.decide.to_comp

def extend {ι : α → Type} (c : α → ℕ) (key : (p : α) → ι p → ℕ) :
    (Σ p, ι p) → ℕ := fun p => Nat.pair (c p.1) (key p.1 p.2)

theorem parent {ι : α → Type} (key : (p : α) → ι p → ℕ) :
    Reads (extend c key) (fun p => c p.1) :=
  (Reads.input _).first.congr fun _ => by simp [extend]

theorem child {ι : α → Type} (key : (p : α) → ι p → ℕ) :
    Reads (extend c key) (fun p => key p.1 p.2) :=
  (Reads.input _).second.congr fun _ => by simp [extend]

#print axioms Reads.pull
end CubicMin.Machine
