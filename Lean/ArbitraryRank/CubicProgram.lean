import CubicCoordinates

/-! One uniform compiler for the input polyhedron, the cubic tensor and their evaluations. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

structure Program (A : Context) where
  n : A → ℕ
  code : A → ℕ
  hn : Knows A n
  hc : Knows A code

namespace Program
variable (q : Program A)

def input (p : A) : Input (q.n p) := parse (q.n p) (q.code p)
def pull (j : Pull D B A) : Program B := ⟨_,_,j.known q.hn,j.known q.hc⟩

def spatial := Shape.fin q.hn
def time := Shape.time q.hn

theorem count : Knows A (fun p => (q.input p).walls.length) :=
  q.hc.first.fields.length.congr fun p => by simp [input,parse]

def walls := Shape.fin q.count
def face (p : A) (i : Fin (q.input p).walls.length) : Wall (q.n p) :=
  (q.input p).walls.get i

variable {i : ∀ p, Fin (q.input p).walls.length} {x : (p : A) → Space (Fin (q.n p))}

theorem face_eq (p : A) (r : Fin (q.input p).walls.length) :
    q.face p r = wall (q.n p) (fieldAt (q.code p).unpair.1 r.val) := by
  have aux (l : List ℕ) (f : ℕ → Wall (q.n p)) (j : Fin (l.map f).length) :
      (l.map f).get j = f (l[j.val]?.getD 0) := by
    rcases j with ⟨i,hi⟩
    have hi' : i < l.length := by simpa using hi
    simp [List.getElem?_eq_getElem hi']
  exact aux (fieldList (q.code p).unpair.1) (wall (q.n p)) r

theorem offset (hi : q.walls.Slot i) :
    Expr D A (fun p => ((q.face p (i p)).offset : ℝ*)) := by
  simp only [face_eq]
  exact Expr.signed (q.hc.first.field hi).second

theorem normal (hi : q.walls.Slot i) :
    Vector D q.spatial (fun p => zvec (q.face p (i p)).normal) := by
  simp only [face_eq]
  exact Vector.point q.hn (q.hc.first.field hi).first

theorem form (hi : q.walls.Slot i) (hx : Vector D q.spatial x) :
    Expr D A (fun p => (q.face p (i p)).form (x p)) := by
  simp only [Wall.form_apply]
  refine q.spatial.sum ?_
  intro B j k hk
  exact ((q.normal hi) j k hk).mul (hx j k hk)

theorem atWall (hi : q.walls.Slot i) (hx : Vector D q.spatial x) :
    Expr D A (fun p => (q.face p (i p)).atPoint (x p)) :=
  (q.offset hi).add (q.form hi hx)

theorem admissible (hx : Vector D q.spatial x) :
    Says D A (fun p => (q.input p).admissible (x p)) := by
  refine (q.walls.all (P := fun p i => 0 ≤ (q.face p i).atPoint (x p)) ?_).congr ?_
  · intro B j _ hi
    exact Expr.zero.le ((q.pull j).atWall hi (hx.pull j))
  intro p
  constructor
  · intro h w hw
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp hw
    exact h r
  exact fun h r => h _ (List.get_mem _ r)

variable {u v w : (p : A) → Space (Index (q.n p))}

theorem raw (hu : Vector D q.time u) (hv : Vector D q.time v) (hw : Vector D q.time w) :
    Expr D A (fun p => (q.input p).raw (u p) (v p) (w p)) := by
  simp only [Input.raw_apply]
  refine q.time.sum ?_
  intro B j l hl
  have h := ((j.known q.hc).second.first.field hl)
  refine (q.time.atP j).sum ?_
  intro C k m hm
  have h' := (k.known h).field hm
  refine ((q.time.atP j).atP k).sum ?_
  intro E r t ht
  have he := Expr.signed (D := D) ((r.known h').field ht)
  exact ((he.mul (((hu j l hl).pull k).pull r)).mul (((hv.pull j) k m hm).pull r)).mul
    (((hw.pull j).pull k) r t ht)

theorem eval (hx : Vector D q.spatial x) :
    Expr D A (fun p => (q.input p).eval (x p)) := by
  simp only [Input.eval_raw]
  exact q.raw hx.aff hx.aff hx.aff

theorem tri (hu : Vector D q.time u) (hv : Vector D q.time v) (hw : Vector D q.time w) :
    Expr D A (fun p => (q.input p).tensor.B (u p) (v p) (w p)) := by
  have hs : Expr D A (fun _ => (6:ℝ*)) := Expr.const (RatVal.alg ⟨6,by norm_num⟩)
  exact ((((((q.raw hu hv hw).add (q.raw hu hw hv)).add (q.raw hv hu hw)).add
    (q.raw hv hw hu)).add (q.raw hw hu hv)).add (q.raw hw hv hu)).div hs

theorem move {v : (p : A) → Space (Fin (q.n p))}
    (hx : Vector D q.spatial x) (hv : Vector D q.spatial v) :
    Says D A (fun p => (q.input p).Move (x p) (v p)) :=
  (q.admissible (hx.add hv)).imp (((q.eval hx).le (q.eval (hx.add hv))).both
    (((q.eval hx).eq (q.eval (hx.add hv))).imp (hx.length.le (hx.add hv).length)))

end Program

#print axioms Program.admissible
#print axioms Program.eval
#print axioms Program.tri
end CubicMin.Machine
