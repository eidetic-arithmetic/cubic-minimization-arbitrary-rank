import CubicElim
import CubicGrowth

/-! Lifting vectors through a constant-rank specialization and detecting
rank in integral coordinates. Neither argument uses orbit closures. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open ArchimedeanClass Hyperreal

variable {x y a b T : ℝ*}
theorem Near.ne_zero (hx : Near x a) (hn : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hn (hx.eq Std.zero.near)

theorem Near.inv (hx : Near x a) (hn : a ≠ 0) : Near x⁻¹ a⁻¹ := by
  have he : ArchimedeanClass.mk x = 0 := by
    by_contra h
    apply hn
    rw [← hx.part, sh, stdPart_eq_zero.mpr h,coe_zero]
  refine ⟨?_,?_⟩
  · rw [Lim,mk_inv,he,neg_zero]
  · rw [← hx.part,sh,sh,stdPart_inv,coe_inv]

theorem Near.div (hx : Near x a) (hy : Near y b) (hn : b ≠ 0) : Near (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv];exact hx.mul (hy.inv hn)

namespace Elim

def spec (x y : ℝ*) := Near y x
theorem spec_relation : Relation spec where
  pivot _ _ h := Near.ne_zero h
  mul _ _ _ _ h k := Near.mul h k
  sub _ _ _ _ h k := Near.sub h k

variable {ι κ : Type} [Fintype ι] {A B : MapV ι κ} {x y : Space ι}

theorem Pair.near (h : Pair spec A B) (hy : NearV y x) :
    NearV (B y) (A x) := by
  intro i
  rw [expand,expand A]
  exact Near.sum fun j _ => (hy j).mul (h i j)

/-- A solution in the special fiber lifts to a solution infinitely
close to it when the generic kernel is at least as large. -/
theorem lift {A B : MapV ι κ} (h : Pair spec A B) (hk : nullity A ≤ nullity B)
    (hx : StdV x) (he : A x = 0) : ∃ y, NearV y x ∧ B y = 0 := by
  by_cases h0 : A = 0
  · have hb := (full_nullity B).mp (((full_nullity A).mpr h0).trans hk)
    exact ⟨_,hx.near,by rw [hb];rfl⟩
  obtain ⟨i,j,ha⟩ := exists_entry h0
  have hb := spec_relation.pivot (h i j) ha
  have hh : nullity (step A i j) ≤ nullity (step B i j) := by
    rw [step_dim ha,step_dim hb]; omega
  obtain ⟨y,hy,hy'⟩ := lift (h.step spec_relation i j) hh hx (step_zero he i j)
  refine ⟨_,?_,correct hb hy'⟩
  have ht : Tiny (B y i / entry B i j) := by
    simpa only [he,Pi.zero_apply,zero_div] using ((h.near hy) i).div (h i j) ha
  simpa only [zero_smul,sub_zero] using hy.sub ((unitV_std j).near.smul ht)
termination_by Fintype.card ι - nullity A
decreasing_by
  have he' := nullity_le (step A i j)
  rw [step_dim ha] at he' ⊢
  omega

end Elim

/-- A ring of frame expressions with the separation property obtained
by clearing all fixed denominators. The frame may depend on the point. -/
structure Grid where
  mem : ℝ* → Prop
  rational : ∀ ⦃x⦄, RatVal x → mem x
  add : ∀ ⦃x y⦄, mem x → mem y → mem (x+y)
  sub : ∀ ⦃x y⦄, mem x → mem y → mem (x-y)
  mul : ∀ ⦃x y⦄, mem x → mem y → mem (x*y)
  separate : ∀ ⦃x⦄, mem x → Tiny x → x = 0

namespace Grid
variable {G : Grid}

theorem sum (G : Grid) {ι : Type*} {s : Finset ι} {f : ι → ℝ*}
    (hf : ∀ i ∈ s, G.mem (f i)) : G.mem (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.rational Zed.zero.rat
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact G.add (hf _ (Finset.mem_insert_self ..)) (ih fun j h => hf j (Finset.mem_insert_of_mem h))

structure Match (G : Grid) (T x y : ℝ*) : Prop where
  grid : G.mem x
  slow : Slow T x
  error : Small T (x-y)

theorem Match.right (hT : Huge T) (h : G.Match T x y) : Slow T y := by
  simpa using h.slow.sub hT (h.error.slow hT)

theorem Match.refl (G : Grid) (hT : Huge T) (hx : RatVal x) : G.Match T x x :=
  ⟨G.rational hx,hT.slow hx.std.lim,by rw [sub_self];exact Small.zero⟩
theorem Match.add (hT : Huge T) (hx : G.Match T x y) (ha : G.Match T a b) :
    G.Match T (x+a) (y+b) := by
  refine ⟨G.add hx.grid ha.grid,hx.slow.add hT ha.slow,?_⟩
  rw [add_sub_add_comm];exact hx.error.add ha.error
theorem Match.sub (hT : Huge T) (hx : G.Match T x y) (ha : G.Match T a b) :
    G.Match T (x-a) (y-b) := by
  refine ⟨G.sub hx.grid ha.grid,hx.slow.sub hT ha.slow,?_⟩
  rw [sub_sub_sub_comm];exact hx.error.sub ha.error
theorem Match.mul (hT : Huge T) (hx : G.Match T x y) (ha : G.Match T a b) :
    G.Match T (x*a) (y*b) := by
  refine ⟨G.mul hx.grid ha.grid,hx.slow.mul ha.slow,?_⟩
  rw [show x*a-y*b=(x-y)*a+y*(a-b) by ring]
  exact (hx.error.mul ha.slow).add ((hx.right hT).mul_small ha.error)
theorem relation (G : Grid) (hT : Huge T) : Elim.Relation (G.Match T) where
  pivot x y h hn he := hn (G.separate h.grid (by simpa [he] using h.error.tiny hT))
  mul _ _ _ _ := Match.mul hT
  sub _ _ _ _ := Match.sub hT

end Grid

#print axioms Elim.lift
#print axioms Grid.relation
end CubicMin
