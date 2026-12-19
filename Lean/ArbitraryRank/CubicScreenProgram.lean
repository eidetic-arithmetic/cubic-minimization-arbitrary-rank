import CubicCheckUnits
import CubicFrameProgram

/-! Every stage uses finitely many candidate covers and power certificates. Compile the same formulas on all inputs. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

open Powers
variable {k m z w L b : A → ℕ} {hk : Knows A k} {hm : Knows A m}
  {u v : (p : A) → Fin (m p) → Op (Index (k p))}
  {f : (p : A) → Marked (Index (k p))}
  {c : (p : A) → Cover (f p) (Fin (m p))}
  {x y : (p : A) → Space (Index (k p))}

theorem Vector.approx {r t : (p : A) → Space (Fin (m p))} (hr : Vector D (Shape.fin hm) r)
    (ht : Vector D (Shape.fin hm) t) (hL : Knows A L) :
    Says D A (fun p => Cover.Approx (L p) (r p) (t p)) := by
  unfold Cover.Approx
  refine (Shape.fin hm).all ?_
  intro B j i hi
  have hv := (hr j i hi).mul (ht j i hi)
  have h := Expr.nat (D := D) (j.known hL)
  exact (hv.le h).both (Expr.one.le (hv.mul h))

theorem Visible.test (h : Visible D hk hm c) (U : Refutations D) (F : Frames.Effective D)
    (hw : Knows A w) (hL : Knows A L) (hb : Knows A b) (hx : Vector D (Shape.time hk) x)
    (hu : Blocks D hk hm u) (hv : Blocks D hk hm v) :
    Says D A (fun p => U.Test (F.atlas (k p)) (c p) (letters (u p) (v p))
      (w p) (L p) (b p) (x p)) := by
  unfold Refutations.Test
  refine Says.allV (Shape.fin hm) ?_
  intro B j r hr _
  refine Says.imp ((Shape.fin (j.known hm)).all fun a i hi => (hr a i hi).pos) ?_
  refine Says.exOpV (Shape.time (j.known hk)) (Shape.fin (j.known hm)) ?_
  intro C l _ _ hg ht
  let e := j.thenDo l
  have hh := h.pull e
  have hy := hg.apply (hx.pull e)
  have hb' := e.known hb
  have he := (hu.pull e).letters (hv.pull e)
  have hp := F.retest hb' he (hx.pull e) hy
  have ha := hh.allows U (e.known hw) hb' (hx.pull e) hy
  have hz := ((hy.box hb').imp ((hy.zbox hb').both ha))
  refine (hh.action hg ht).both ((Vector.approx (hm := e.known hm)
    (hr.pull l) ht (e.known hL)).both (hp.both ?_))
  exact hz.congr fun _ => ⟨fun h b => ⟨(h b).1.1,(h b).2⟩,fun h b => ⟨⟨(h b).1,b⟩,(h b).2⟩⟩

theorem Mark.checks (h : Mark D (Shape.time hk) f) (U : Refutations D) (F : Frames.Effective D)
    (hz : Knows A z) (hb : Knows A b) (hx : Vector D (Shape.time hk) x) :
    Says D A (fun p => (Sheet.read (z p)).Checks U (F.atlas (k p)) (f p) (b p) (x p)) := by
  let m := fun p => (Sheet.read (z p)).m
  have hm : Knows A m := hz.first.first.first
  have ha := Blocks.alg D hk hm hz.first.first.second
  have hd := Blocks.alg D hk hm hz.first.second.first
  have hp := Blocks.int D hk hm hz.first.second.second
  have hn := Blocks.int D hk hm hz.second.first.first
  unfold Sheet.Checks
  refine Blocks.ifCover h ha hd (fun _ _ => read_alg _ _ _) (fun _ _ => read_alg _ _ _) ?_
  intro B j c hu hv
  have hh : Visible D (j.known hk) (j.known hm) c := ⟨h.pull j,hu,hv⟩
  have hw := j.known hz.second.first.second
  have hL := j.known hz.second.second.first
  have he := hh.basis hw hL (j.known hz.second.second.second) (hp.pull j) (hn.pull j)
    (fun _ _ => read_z _ _) (fun _ _ => read_z _ _)
  exact he.imp (hh.test U F hw hL (j.known hb) (hx.pull j) (hp.pull j) (hn.pull j))

theorem Mark.screens (h : Mark D (Shape.time hk) f) (U : Refutations D) (F : Frames.Effective D)
    (hb : Knows A b) (hx : Vector D (Shape.time hk) x) :
    Says D A (fun p => U.Screens (F.atlas (k p)) (f p) (b p) (x p)) := by
  unfold Refutations.Screens
  refine Says.through hb ?_
  intro B j _ hz
  exact Mark.checks (hk := j.known hk) (h.pull j) U F hz (j.known hb) (hx.pull j)

#print axioms Visible.test
#print axioms Mark.screens
end CubicMin.Machine
