import CubicLoops

/-! Natural number programs acting on finite lists with parameters. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical


variable {α β γ : Type} [Primcodable β] [Primcodable γ] {c : α → ℕ}
  {u : α → β} {v w : α → List β}

theorem Reads.cons (h : Reads c u) (hv : Reads c v) :
    Reads c (fun p => u p :: v p) := h.zip hv Computable.list_cons

theorem Reads.singleton (h : Reads c u) :
    Reads c (fun p => [u p]) := h.cons (Reads.const [])

theorem Reads.append (h : Reads c v) (hw : Reads c w) :
    Reads c (fun p => v p ++ w p) := h.zip hw Computable.list_append

theorem Reads.maps [Inhabited β] {f : α → β → γ}
    (h : Reads c v) (body : ∀ {σ : Type} {d : σ → ℕ} (j : σ → α),
      Reads d (fun p => c (j p)) → ∀ b : σ → β, Reads d b →
      Reads d (fun p => f (j p) (b p))) :
    Reads c (fun p => (v p).map (f p)) := by
  let k := index (fun p => (v p).length)
  have hu := parent (c := c) k
  have ht := child (c := c) k
  have hb := (h.pull (a := Sigma.fst) hu).get (i := Sigma.snd) ht
  have hm := Reads.ofFn (v := fun p i => f p ((v p).get i)) h.length
    (body Sigma.fst hu _ hb)
  refine hm.congr fun p => ?_
  change List.ofFn (f p ∘ (v p).get) = _
  rw [← List.map_ofFn,List.ofFn_get]

theorem Reads.flat [Inhabited β] {f : α → β → List γ}
    (h : Reads c v) (body : ∀ {σ : Type} {d : σ → ℕ} (j : σ → α),
      Reads d (fun p => c (j p)) → ∀ b : σ → β, Reads d b →
      Reads d (fun p => f (j p) (b p))) :
    Reads c (fun p => (v p).flatMap (f p)) :=
  ((h.maps (f := f) body).map Primrec.list_flatten.to_comp).congr fun p => by
    rw [List.flatMap_def]


#print axioms Reads.maps
#print axioms Reads.flat
end CubicMin.Machine
