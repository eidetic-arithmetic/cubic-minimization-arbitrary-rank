import CubicRational

/-! The affine rational chart and the second difference obstruction. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Model
variable {ι κ : Type} {p : Model ι κ} {x y z r d : Space ι}

def RationalData (p : Model ι κ) : Prop :=
  (∀ ⦃x y z⦄, RatV x → RatV y → RatV z → RatVal (p.B x y z)) ∧
  (∀ ⦃x y⦄, RatV x → RatV y → RatVal (p.A x y)) ∧
  (∀ ⦃x⦄, RatV x → RatVal (p.L x)) ∧ RatVal p.c

def Rad (p : Model ι κ) (r : Space ι) : Prop := ∀ y z, p.B r y z = 0

def Regular (p : Model ι κ) : Prop := ∀ r, p.Rad r → r = 0

/-- A preferred point deep in a rational chart has strictly positive
second difference in each fixed nonzero lattice direction. -/
def StrictMoves (p : Model ι κ) (y : Space ι) : Prop :=
  ∀ ⦃r⦄, ZedV r → r ≠ 0 → 2 * p.F y < p.F (y+r) + p.F (y-r)

theorem second (p : Model ι κ) (y r : Space ι) :
    p.F (y+r) + p.F (y-r) = 2 * p.F y + 2 * (p.H y r + p.Q r) := by
  have h1 := p.expand_F y r 1
  have h2 := p.expand_F y r (-1)
  rw [one_smul] at h1
  rw [neg_smul,one_smul,← sub_eq_add_neg] at h2
  rw [h1,h2]
  ring

theorem Rad.mem (h : p.Rad r) (d : Space ι) : r ∈ p.W d :=
  mem_W.mpr fun x => (p.swap d r x).trans (h _ _)

theorem Rad.H (h : p.Rad r) (y : Space ι) : p.H y r = 0 := by
  rw [Model.H,p.swap y r r,h,mul_zero]

variable [Fintype ι]

theorem RationalData.clear (hp : p.RationalData) (hr : p.Rad r) (hn : r ≠ 0) :
    ∃ u, ZedV u ∧ u ≠ 0 ∧ p.Rad u := by
  obtain ⟨u,hu,hu',he⟩ := clear_relations hn
  have h (i j : ι) : p.B u (unitV i) (unitV j) = 0 :=
    he (l := (p.B.flip (unitV i)).flip (unitV j))
      (fun k => hp.1 (unitV_zed k).rat (unitV_zed i).rat (unitV_zed j).rat)
      (hr _ _)
  refine ⟨u,hu,hu',fun x y => ?_⟩
  conv_lhs => rw [← unitV_sum x, ← unitV_sum y]
  simp [map_sum,LinearMap.sum_apply,h]

theorem generic_A (hp : p.RationalData) (hr : p.Rad r) (hz : ZedV r)
    (hg : Generic x) (hx : x ∈ p.U d) : ∀ v, p.A r v = 0 :=
  hg (l := p.A r) (fun i => hp.2.1 hz.rat (unitV_zed i).rat)
    ((p.sym r x).trans ((mem_U.mp hx).2 r (hr.mem d)))

theorem regular_of_generic (hp : p.RationalData) (hg : Generic x)
    (hx : x ∈ p.U d) (hm : p.StrictMoves y) : p.Regular := by
  intro r hr
  by_contra hn
  obtain ⟨u,hu,hu',he⟩ := hp.clear hr hn
  have hq : p.Q u = 0 := generic_A hp he hu hg hx u
  have hlt := hm hu hu'
  rw [second,he.H,hq,add_zero,mul_zero,add_zero] at hlt
  exact hlt.false

theorem EndFlag.regular [Fintype κ] (hf : p.EndFlag y d z)
    (hs : p.Signs) (hp : p.RationalData) (hy : Free y) (hm : p.StrictMoves y) : p.Regular :=
  regular_of_generic hp (hy.shift hf.finite)
    ((hs.flat_iff hf.inside hf.dir).mp hf.flat) hm

#print axioms EndFlag.regular
end CubicMin.Model
