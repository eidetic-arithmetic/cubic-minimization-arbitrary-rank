import CubicQZone
import Mathlib.Tactic.Ring

/-! A computably presented integer polynomial ring. A sum of monomials minus a sum of monomials always suffices. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

abbrev Word := List ℕ
abbrev Block := List Word
abbrev Poly := Block × Block
abbrev Input := ℕ → ℝ

def evalB (v : Input) (x : Block) := (x.map (fun a => (a.map v).prod)).sum
def read (v : Input) (p : Poly) := evalB v p.1 - evalB v p.2
def plus (x y : Poly) : Poly := (x.1 ++ y.1,x.2 ++ y.2)
def flip (x : Poly) : Poly := (x.2,x.1)
def minus (x y : Poly) := plus x (flip y)
def cross (x y : Block) := x.flatMap fun a => y.map fun b => a ++ b
def times (x y : Poly) : Poly :=
  (cross x.1 y.1 ++ cross x.2 y.2,cross x.1 y.2 ++ cross x.2 y.1)
def pvar (i : ℕ) : Poly := ([[i]],[])
def pzero : Poly := ([],[])
def pone : Poly := ([[]],[])

variable (v : Input)

theorem evalB_plus (x y) : evalB v (x ++ y) = evalB v x + evalB v y := by
  simp [evalB]

theorem evalB_cross (x y) : evalB v (cross x y) = evalB v x * evalB v y := by
  induction x with
  | nil => simp [cross,evalB]
  | cons a x ih =>
    have he : cross (a::x) y = (y.map fun b => a ++ b) ++ cross x y := by simp [cross]
    rw [he,evalB_plus,ih]
    simp [evalB,Function.comp_def,add_mul]
    clear ih he
    induction y with
    | nil => simp
    | cons b l ih => simp [ih,mul_add]

@[simp] theorem read_zero : read v pzero = 0 := by simp [read,pzero,evalB]
@[simp] theorem read_one : read v pone = 1 := by simp [read,pone,evalB]
@[simp] theorem read_var (i) : read v (pvar i) = v i := by simp [read,pvar,evalB]
@[simp] theorem read_flip (x) : read v (flip x) = -read v x := by simp [read,flip]
@[simp] theorem read_plus (x y) : read v (plus x y) = read v x + read v y := by
  simp only [read,plus,evalB_plus]
  ring
@[simp] theorem read_minus (x y) : read v (minus x y) = read v x - read v y := by
  simp [minus,sub_eq_add_neg]
@[simp] theorem read_times (x y) : read v (times x y) = read v x * read v y := by
  simp only [read,times,evalB_plus,evalB_cross]
  ring

variable {α : Type} {c : α → ℕ} {x y : α → Block} {p q : α → Poly}
theorem c_cross (hx : Reads c x) (hy : Reads c y) :
    Reads c (fun p => cross (x p) (y p)) := by
  unfold cross
  refine hx.flat ?_
  intro σ d j hj a ha
  refine (hy.pull (a := j) hj).maps ?_
  intro τ e k hk b hb
  exact (ha.pull (a := k) hk).append hb

theorem c_flip (h : Reads c p) : Reads c (fun i => flip (p i)) := h.snd.pair h.fst
theorem c_plus (h : Reads c p) (g : Reads c q) :
    Reads c (fun i => plus (p i) (q i)) :=
  (h.fst.append g.fst).pair (h.snd.append g.snd)
theorem c_minus (h : Reads c p) (g : Reads c q) :
    Reads c (fun i => minus (p i) (q i)) := c_plus h (c_flip g)
theorem c_times (h : Reads c p) (g : Reads c q) :
    Reads c (fun i => times (p i) (q i)) :=
  ((c_cross h.fst g.fst).append (c_cross h.snd g.snd)).pair
    ((c_cross h.fst g.snd).append (c_cross h.snd g.fst))

#print axioms read_times
#print axioms c_times
end CubicMin.Machine.QE
