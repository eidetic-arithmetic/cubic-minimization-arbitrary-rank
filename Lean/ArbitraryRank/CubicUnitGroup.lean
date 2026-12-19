import CubicNormalized

/-! The algebraic unit input seen by the real sieve. A finite list
of integral transformations carries the word problem for signs.
Logarithmic approximation is expressed by ordinary polynomial bounds. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι β : Type} {f : Marked ι} {c : Cover f β} {s : Finset (Op ι)}
  {g h : Op ι} {t r : Space β} {x : Space ι}

namespace Generated
theorem id : Generated s LinearMap.id := ⟨0,Finset.mem_singleton_self _⟩

theorem extend (hg : g ∈ s) (hh : Generated s h) : Generated s (g.comp h) := by
  obtain ⟨n,hn⟩ := hh
  exact ⟨n+1,words_succ.mpr (.inr ⟨g,hg,h,hn,rfl⟩)⟩

theorem single (hg : g ∈ s) : Generated s g := extend hg id

theorem comp (hg : Generated s g) (hh : Generated s h) : Generated s (g.comp h) := by
  obtain ⟨n,hn⟩ := hg
  exact words_induction (p := fun a => Generated s (a.comp h)) hn hh
    fun v hb a he => extend (g := v) (h := a.comp h) hb he
end Generated

namespace Cover
variable [Fintype β]

theorem Action.id : c.Action LinearMap.id (1 : Space β) := by
  refine ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => zero_lt_one,?_,?_,
    fun _ _ => rfl⟩ <;> exact fun _ _ => (one_smul _ _).symm

theorem Action.comp (hg : c.Action g t) (hh : c.Action h r) :
    c.Action (g.comp h) (t*r) := by
  refine ⟨fun _ => (hg.time _).trans (hh.time _),fun _ _ _ =>
    (hg.preserves ..).trans (hh.preserves ..),?_,?_,fun i => mul_pos (hg.pos i) (hh.pos i),?_,?_,?_⟩
  · intro y;rw [LinearMap.comp_apply,hh.left,hg.left]
  · intro y;rw [LinearMap.comp_apply,hg.right,hh.right]
  · intro i y;rw [LinearMap.comp_apply,hh.high,map_smul,hg.high,smul_smul,mul_comm,Pi.mul_apply]
  · intro i y;rw [LinearMap.comp_apply,hg.high',hh.high',smul_smul,Pi.mul_apply]
  · intro i y;rw [LinearMap.comp_apply,hh.low,hg.low];rfl

def Approx (C : ℕ) (r t : Space β) : Prop :=
  ∀ i, r i * t i ≤ (C : ℝ*) ∧ 1 ≤ (r i * t i) * (C : ℝ*)

def UnitAction (c : Cover f β) (g : Op ι) : Prop :=
  ZMap g ∧ ∃ t, AlgV t ∧ c.Action g t

theorem UnitAction.id : c.UnitAction LinearMap.id :=
  ⟨ZMap.id,1,fun _ => Alg.one,Action.id⟩

theorem UnitAction.comp (hg : c.UnitAction g) (hh : c.UnitAction h) : c.UnitAction (g.comp h) := by
  obtain ⟨hz,t,ht,hg⟩ := hg
  obtain ⟨hz',r,hr,hh⟩ := hh
  exact ⟨hz.comp hz',t*r,fun i => (ht i).mul (hr i),hg.comp hh⟩

structure Group (c : Cover f β) where
  gen : Finset (Op ι)
  ok : ∀ g ∈ gen, c.UnitAction g
  C : ℕ
  cover : ∀ ⦃r : Space β⦄, StdV r → (∀ i, 0 < r i) →
    ∃ g h t, Generated gen g ∧ Generated gen h ∧ (∀ x, h (g x) = x) ∧
      StdV t ∧ c.Action g t ∧ Approx C r t

namespace Group
variable (G : c.Group)

theorem valid (hg : Generated G.gen g) : c.UnitAction g := by
  obtain ⟨n,hn⟩ := hg
  exact words_induction (p := c.UnitAction) hn UnitAction.id
    fun _ ha _ hb => (G.ok _ ha).comp hb

theorem lattice (hg : Generated G.gen g) (hx : ZedV x) : ZedV (g x) := (G.valid hg).1 hx

theorem time (hg : Generated G.gen g) (x) : f.time (g x) = f.time x := by
  obtain ⟨-,t,-,ht⟩ := G.valid hg
  exact ht.time _

theorem preserves (hg : Generated G.gen g) (x y z) : f.B (g x) (g y) (g z) = f.B x y z := by
  obtain ⟨-,t,-,ht⟩ := G.valid hg
  exact ht.preserves ..

theorem tilts [Fintype ι] {P : Space ι → Prop} {q u : Space ι}
    (ha : f.Axis u) (hq : Depth f P q u) : ∀ g ∈ G.gen, Tilt f (c.Rays P) g := by
  intro g hg
  obtain ⟨hz,t,ht,he⟩ := G.ok g hg
  exact he.tilt ha hq hz.rat.std ht.std

end Group
end Cover
#print axioms Cover.Group.valid
end CubicMin
