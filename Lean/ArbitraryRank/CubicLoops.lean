import CubicMachine
import Mathlib.Data.Fin.Tuple.Basic

/-! Loop bounds are part of the input. A single program handles every
finite dimension. There is no fixed-length vector instance in these rules. -/

set_option autoImplicit false
namespace CubicMin.Machine
variable {α β γ : Type} [Primcodable β] [Primcodable γ]
  {c : α → ℕ} {n m : α → ℕ}

theorem Reads.pow (h : Reads c n) (hm : Reads c m) :
    Reads c (fun p => n p ^ m p) :=
  h.zip hm (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp

theorem Reads.quot (h : Reads c n) (hm : Reads c m) :
    Reads c (fun p => n p / m p) := h.zip hm Primrec.nat_div.to_comp

theorem Reads.rem (h : Reads c n) (hm : Reads c m) :
    Reads c (fun p => n p % m p) := h.zip hm Primrec.nat_mod.to_comp

abbrev index (n : α → ℕ) (p : α) (i : Fin (n p)) := i.val

theorem loop {P : α → ℕ → β → Prop} (hn : Reads c n)
    {init : ℕ → β} (h0 : Computable init)
    {step : ℕ → ℕ × β → β} (hs : Computable₂ step)
    (base : ∀ p, P p 0 (init (c p)))
    (next : ∀ p i, i < n p → ∀ v, P p i v → P p (i+1) (step (c p) (i,v))) :
    ∃ g : ℕ → β, Computable g ∧ ∀ p, P p (n p) (g (c p)) := by
  obtain ⟨N,hN,eN⟩ := hn
  refine ⟨_, hN.nat_rec h0 hs, fun p => ?_⟩
  have hi (i) (h : i ≤ n p) :
      P p i (Nat.rec (init (c p)) (fun j v => step (c p) (j,v)) i) := by
    induction i with
    | zero => exact base p
    | succ i ih => exact next p i h _ (ih (Nat.le_of_succ_le h))
  simpa only [eN] using hi (n p) le_rfl

theorem fold {P : α → ℕ → β → Prop} {T : α → ℕ → γ → Prop} (hn : Reads c n)
    {init : ℕ → β} (h0 : Computable init)
    {term : ℕ → γ} (ht : Computable term) {step : β → γ → β} (hs : Computable₂ step)
    (base : ∀ p, P p 0 (init (c p)))
    (entry : ∀ p i, i < n p → T p i (term (Nat.pair (c p) i)))
    (next : ∀ p i, i < n p → ∀ v w, P p i v → T p i w → P p (i+1) (step v w)) :
    ∃ g : ℕ → β, Computable g ∧ ∀ p, P p (n p) (g (c p)) := by
  apply loop hn h0 (step := fun x y => step y.2 (term (Nat.pair x y.1))) _ base
  · exact fun p i hi v hv => next p i hi v _ hv (entry p i hi)
  · exact (hs.comp (Computable.snd.comp Computable.snd)
      (ht.comp (Primrec₂.natPair.to_comp.comp Computable.fst
        (Computable.fst.comp Computable.snd)))).to₂

theorem Reads.ofFn {v : (p : α) → Fin (n p) → β} (hn : Reads c n)
    (hv : Reads (extend c (index n)) (fun p => v p.1 p.2)) :
    Reads c (fun p => List.ofFn (v p)) := by
  obtain ⟨F,hF,eF⟩ := hv
  let T (p : α) (i : ℕ) (w : β) := ∀ h : i < n p, w = v p ⟨i,h⟩
  let P (p : α) (i : ℕ) (l : List β) :=
    l.length = i ∧ ∀ j < i, ∀ h : j < n p, l[j]? = some (v p ⟨j,h⟩)
  have h : ∃ g : ℕ → List β, Computable g ∧ ∀ p, P p (n p) (g (c p)) := by
    refine fold (T := T) hn (Computable.const []) hF Computable.list_concat
      (fun _ => ⟨rfl,by simp⟩) (fun p i h _ => eF ⟨p,i,h⟩) ?_
    rintro p i hi v' w ⟨hl,he⟩ hw
    refine ⟨by simp [hl],?_⟩
    intro j hj hj'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · rw [List.getElem?_append_left (by omega)]
      exact he _ h hj'
    rw [List.getElem?_append_right (by omega),hl,Nat.sub_self]
    exact congrArg some (hw hj')
  obtain ⟨g,hg,h⟩ := h
  refine ⟨g,hg,fun p => ?_⟩
  apply List.ext_getElem
  · rw [(h p).1,List.length_ofFn]
  intro j hj hj'
  have hu := (h p).2 j (by rwa [← (h p).1]) (by rwa [← (h p).1])
  rw [List.getElem?_eq_getElem hj] at hu
  simpa only [List.getElem_ofFn] using Option.some.inj hu

theorem Reads.get [Inhabited β] {l : α → List β} {i : ∀ p, Fin (l p).length}
    (hl : Reads c l) (hi : Reads c (fun p => (i p).val)) :
    Reads c (fun p => (l p).get (i p)) :=
  (hl.atD hi default).congr fun p => by rw [List.getElem?_eq_getElem (i p).isLt];rfl

theorem choose {p : ℕ → ℕ → Bool} (hp : Computable₂ p)
    (h : ∀ x, ∃ i, p x i = true) :
    ∃ f, Computable f ∧ ∀ x, p x (f x) = true := by
  have hh (x) : ∃ i, i ∈ Nat.rfind (fun n => Part.some (p x n)) := by
    obtain ⟨_,ha⟩ := h x
    obtain ⟨i,hi,_⟩ := Nat.rfind_min' (p := p x) ha
    exact ⟨i,hi⟩
  choose f hf using hh
  have hc : Partrec₂ (fun x n => Part.some (p x n)) := hp.partrec₂
  refine ⟨f,(Partrec.rfind hc).of_eq_tot hf,fun x => ?_⟩
  exact (Nat.rfind_spec (hf x)).choose_spec

#print axioms loop
#print axioms choose
end CubicMin.Machine
