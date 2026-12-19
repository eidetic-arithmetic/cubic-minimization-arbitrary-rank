import CubicQBind

/-! Weakening under a fresh coordinate, implemented by renaming variable occurrences. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

def raiseB (s : Block) := s.map fun a => a.map Nat.succ
def raiseP (s : Poly) : Poly := (raiseB s.1,raiseB s.2)
def raiseC (s : Clause) : Clause := s.map fun a => (a.1,raiseP a.2)
def raisePiece (s : Piece) : Piece := (raiseC s.1,raiseP s.2.1,raiseP s.2.2)

@[simp] theorem push_zero (x v) : push x v 0 = x := by simp [push]
@[simp] theorem push_succ (x v i) : push x v (i+1) = v i := by simp [push]
@[simp] theorem eval_raiseB (s x v) : evalB (push x v) (raiseB s) = evalB v s := by
  simp [evalB,raiseB,Function.comp_def]
@[simp] theorem read_raiseP (s x v) : read (push x v) (raiseP s) = read v s := by
  simp [read,raiseP]
@[simp] theorem pass_raiseC (s x v) : pass (push x v) (raiseC s) ↔ pass v s := by
  constructor
  · intro h a ha
    simpa only [read_raiseP] using h _ (List.mem_map_of_mem ha)
  intro h b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  simpa only [read_raiseP] using h a ha
@[simp] theorem rep_raise (s x v y) :
    rep (push x v) y (s.map raisePiece) ↔ rep v y s := by
  have hv (a : Piece) : valid (push x v) (raisePiece a).2 y ↔ valid v a.2 y := by
    simp [valid,raisePiece]
  constructor
  · rintro ⟨⟨w,hw,hp⟩,h⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact ⟨⟨a,ha,(pass_raiseC ..).mp hp⟩,fun b hb pb => (hv b).mp
      (h _ (List.mem_map_of_mem hb) ((pass_raiseC ..).mpr pb))⟩
  rintro ⟨⟨a,ha,hp⟩,h⟩
  refine ⟨⟨_,List.mem_map_of_mem ha,(pass_raiseC ..).mpr hp⟩,?_⟩
  intro w hw pw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
  exact (hv b).mpr (h b hb ((pass_raiseC ..).mp pw))

variable {α : Type} {c : α → ℕ}

theorem c_raiseB {s : α → Block} (h : Reads c s) : Reads c (fun p => raiseB (s p)) :=
  h.maps (f := fun _ (a : Word) => a.map Nat.succ) fun _ _ _ hv =>
    hv.maps (f := fun _ => Nat.succ) fun _ _ _ hi => hi.succ

theorem c_raiseP {s : α → Poly} (h : Reads c s) : Reads c (fun p => raiseP (s p)) :=
  (c_raiseB h.fst).pair (c_raiseB h.snd)

theorem c_raise {s : α → Code} (h : Reads c s) :
    Reads c (fun p => (s p).map raisePiece) := by
  refine h.maps (f := fun _ => raisePiece) ?_
  intro σ d j hj a ha
  have he : Reads d (fun p => raiseC (a p).1) :=
    ha.fst.maps (f := fun _ (e : Atom) => (e.1,raiseP e.2)) fun _ _ _ he => he.fst.pair (c_raiseP he.snd)
  exact he.pair ((c_raiseP ha.snd.fst).pair (c_raiseP ha.snd.snd))

theorem previous {β : Type} [Primcodable β] {f : A → β} (h : Seen A f) :
    Seen (above A) (fun p => f p.1) :=
  h.pull (a := fun p : above A => p.1) (Reads.input _)

theorem Expr.lift {f : A → ℝ} (h : Expr A f) : Expr (above A) (fun p => f p.1) := by
  obtain ⟨v,hv,ev⟩ := h
  exact ⟨_,c_raise (previous hv),fun p => (rep_raise ..).mpr (ev p.1)⟩

theorem Says.lift {P : A → Prop} (h : Says A P) : Says (above A) (fun p => P p.1) :=
  Expr.lift h

theorem Expr.top : Expr (above A) (fun p => p.2) :=
  (input (A := above A) (Reads.const 0)).congr fun p => push_zero p.2 (A.env p.1)

#print axioms rep_raise
#print axioms Expr.lift
end CubicMin.Machine.QE
