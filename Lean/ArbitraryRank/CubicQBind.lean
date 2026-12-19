import CubicQProject

/-! Projection of any represented predicate and universal quantification. The real assignment is never fed to the program. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

def positive (a : Piece) : Clause := (true,a.2.1)::a.1

def holds (v : Input) (l : Code) := ∃ a ∈ l, pass v (positive a)

theorem rep.holds_iff {v : Input} {l : Code} {x : ℝ} (h : rep v x l) :
    holds v l ↔ 0 < x := by
  have hh (a : Piece) : pass v (positive a) ↔ 0 < read v a.2.1 ∧ pass v a.1 := by
    rw [positive,pass,List.forall_mem_cons]
    simp only [RealQE.accepts,ite_true,pass]
  constructor
  · rintro ⟨a,ha,hp⟩
    obtain ⟨h1,h2⟩ := (hh a).mp hp
    obtain ⟨hd,rfl⟩ := h.2 a ha h2
    exact div_pos h1 hd
  intro hx
  obtain ⟨a,ha,hp⟩ := h.1
  obtain ⟨hd,rfl⟩ := h.2 a ha hp
  exact ⟨a,ha,(hh a).mpr ⟨(div_pos_iff_of_pos_right hd).mp hx,hp⟩⟩

def above (A : Zone) : Zone where
  α := A × ℝ
  data p := A.data p.1
  env p := push p.2 (A.env p.1)

theorem Says.program {P : A → Prop} (h : Says A P) :
    ∃ f : ℕ → Code, Computable f ∧ ∀ p, holds (A.env p) (f (A.data p)) ↔ P p := by
  obtain ⟨f,hf,he⟩ := Build.program h
  exact ⟨f,hf,fun p => (he p).holds_iff.trans RealQE.flag_pos⟩

theorem Says.ex {P : A → ℝ → Prop} (h : Says (above A) (fun p => P p.1 p.2)) :
    Says A (fun p => ∃ x, P p x) := by
  obtain ⟨f,hf,he⟩ := h.program
  have ht : Seen A (fun p => f (A.data p)) := (Reads.input _).map hf
  refine (Says.anyList (P := fun p a => ∃ x, pass (push x (A.env p)) (positive a)) ht ?_).congr ?_
  · intro B j a ha
    have hc : Seen B (fun p => positive (a p)) :=
      ((Reads.const true).pair ha.snd.fst).cons ha.fst
    exact (project hc).congr fun p => by rw [j.env]
  intro p
  have hv (x) : holds (push x (A.env p)) (f (A.data p)) ↔ P p x := he (p,x)
  simp only [← hv,holds]
  exact ⟨fun ⟨a,ha,x,hx⟩ => ⟨x,a,ha,hx⟩,fun ⟨x,a,ha,hx⟩ => ⟨a,ha,x,hx⟩⟩

theorem Says.all {P : A → ℝ → Prop} (h : Says (above A) (fun p => P p.1 p.2)) :
    Says A (fun p => ∀ x, P p x) :=
  (ex (P := fun p x => ¬ P p x) h.no).no.congr fun _ => by simp

#print axioms Says.program
#print axioms Says.ex
end CubicMin.Machine.QE
