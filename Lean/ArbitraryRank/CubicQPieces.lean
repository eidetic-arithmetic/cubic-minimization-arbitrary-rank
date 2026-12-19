import CubicQPoly
import CubicRealCount

/-! Semantics of finite lists of guarded quotients, with positive denominators on their guards. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

abbrev Atom := Bool × Poly
abbrev Clause := List Atom
abbrev Frac := Poly × Poly
abbrev Piece := Clause × Frac
abbrev Code := List Piece

def pass (v : Input) (c : Clause) := ∀ a ∈ c, RealQE.accepts a.1 (read v a.2)
def valid (v : Input) (a : Frac) (x : ℝ) :=
  0 < read v a.2 ∧ read v a.1 / read v a.2 = x
def rep (v : Input) (x : ℝ) (l : Code) :=
  (∃ a ∈ l, pass v a.1) ∧ ∀ a ∈ l, pass v a.1 → valid v a.2 x

def Expr (A : Zone) (f : A → ℝ) := Build A fun p => rep (A.env p) (f p)
abbrev Says (A : Zone) (P : A → Prop) := Expr A (fun p => RealQE.flag (P p))

@[simp] theorem pass_nil (v) : pass v [] := by simp [pass]
@[simp] theorem pass_append (v c d) : pass v (c ++ d) ↔ pass v c ∧ pass v d := by
  simp [pass,or_imp,forall_and]

variable {f g : A → ℝ} {P Q : A → Prop}

theorem Expr.pull (h : Expr A f) (j : Wire B A) : Expr B (fun p => f (j p)) := by
  obtain ⟨v,hv,ev⟩ := h
  exact ⟨_,j.see hv,fun p => by dsimp only;rw [← j.env];exact ev (j p)⟩

theorem Says.pull (h : Says A P) (j : Wire B A) : Says B (fun p => P (j p)) := Expr.pull h j

theorem Expr.congr (h : Expr A f) (he : ∀ p, f p = g p) : Expr A g :=
  (funext he : f = g) ▸ h

theorem Says.congr (h : Says A P) (he : ∀ p, P p ↔ Q p) : Says A Q :=
  (show P = Q from funext fun p => propext (he p)) ▸ h

theorem Expr.ofPoly {a : A → Poly} (h : Seen A a) :
    Expr A (fun p => read (A.env p) (a p)) := by
  refine ⟨_,((Reads.const ([] : Clause)).pair (h.pair (Reads.const pone))).singleton,fun p => ?_⟩
  simp [rep,valid]

theorem Expr.zero : Expr A (fun _ => 0) :=
  (ofPoly (a := fun _ => pzero) (Reads.const _)).congr fun _ => read_zero _

theorem Expr.one : Expr A (fun _ => 1) :=
  (ofPoly (a := fun _ => pone) (Reads.const _)).congr fun _ => read_one _

theorem Expr.input {i : A → ℕ} (hi : Seen A i) : Expr A (fun p => A.env p (i p)) :=
  (ofPoly (a := fun p => pvar (i p))
    (hi.singleton.singleton.pair (Reads.const []))).congr fun _ => read_var _ _

def blend (op : Frac → Frac → Frac) (a b : Code) : Code :=
  a.flatMap fun x => b.map fun y => (x.1 ++ y.1,op x.2 y.2)

theorem Expr.binary (h : Expr A f) (g' : Expr A g)
    (op : Frac → Frac → Frac) (fn : ℝ → ℝ → ℝ)
    (hc : ∀ {α : Type} {c : α → ℕ} {a b : α → Frac}, Reads c a → Reads c b →
      Reads c (fun p => op (a p) (b p)))
    (hs : ∀ {v a b x y}, valid v a x → valid v b y → valid v (op a b) (fn x y)) :
    Expr A (fun p => fn (f p) (g p)) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := g'
  refine ⟨fun p => blend op (a p) (b p),?_,fun p => ?_⟩
  · unfold blend
    refine ha.flat ?_
    intro σ d j hj x hx
    refine (hb.pull (a := j) hj).maps ?_
    intro τ e k hk y hy
    have h := hx.pull (a := k) hk
    exact (h.fst.append hy.fst).pair (hc h.snd hy.snd)
  constructor
  · obtain ⟨x,hx,px⟩ := (ea p).1
    obtain ⟨y,hy,py⟩ := (eb p).1
    exact ⟨_,List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,hy,rfl⟩⟩,
      (pass_append ..).mpr ⟨px,py⟩⟩
  intro z hz hp
  obtain ⟨x,hx,hxy⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hxy
  exact hs ((ea p).2 x hx ((pass_append ..).mp hp).1)
    ((eb p).2 y hy ((pass_append ..).mp hp).2)

#print axioms Expr.input
#print axioms Expr.binary
end CubicMin.Machine.QE
