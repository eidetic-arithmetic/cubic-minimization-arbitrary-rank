import Squares.Parameter

/-!
Integer strict midpoint convexity and a lower bound force finite
sublevels on a full lattice. This also supplies a converse test:
an infinite sublevel of a bounded-below quadratic forces a flat line.
-/
namespace Squares.One
open Set
variable {I : Type}

def StrictMidpoint (f : (I → ℤ) → ℤ) :=
  ∀ m v, v ≠ 0 → 2 * f m < f (m+v) + f (m-v)

def colour (z : I → ℤ) : Residue I 2 := fun i =>
  ⟨z i % 2,Int.emod_nonneg _ (by decide), (Int.emod_lt_abs _ (by decide)).le⟩

theorem common_colour {a z : I → ℤ} (hc : colour z = colour a) (hne : z ≠ a) :
    ∃ m v, v ≠ (0 : I → ℤ) ∧ z = m+v ∧ a = m-v := by
  have e (i : I) : 2 ∣ z i - a i := by
    have h : z i % 2 = a i % 2 := congrArg Subtype.val (congrFun hc i)
    exact Int.modEq_iff_dvd.mp (show a i ≡ z i [ZMOD 2] from h.symm)
  choose v hv using e
  have h1 : z = (a+v)+v := by
    funext i
    simp only [Pi.add_apply]
    have := hv i
    omega
  exact ⟨a+v,v,by rintro rfl; simp [hne] at h1,h1,(add_sub_cancel_right _ _).symm⟩

variable [Fintype I] {f : (I → ℤ) → ℤ}

theorem StrictMidpoint.step (h : StrictMidpoint f) (b : ℤ)
    (hl : {z | f z ≤ b-1}.Finite) : {z | f z ≤ b}.Finite := by
  apply Set.Finite.of_finite_fibers colour (Set.toFinite _)
  rintro _ ⟨a,ha,rfl⟩
  let twice := fun m : I → ℤ => m+m-a
  refine ((hl.image twice).insert a).subset ?_
  rintro z ⟨hz,hc⟩
  by_cases he : z = a
  · exact Or.inl he
  obtain ⟨m,v,hv,hz',ha'⟩ := common_colour (show colour z = colour a from hc) he
  refine Or.inr ⟨m,?_,?_⟩
  · have h1 := h m v hv
    rw [← hz',← ha'] at h1
    change f z ≤ b at hz
    change f a ≤ b at ha
    change f m ≤ b-1
    omega
  · unfold twice
    rw [ha',hz']
    abel

theorem StrictMidpoint.finite (h : StrictMidpoint f) (hb : ∃ l, ∀ z, l ≤ f z) :
    ∀ b, {z | f z ≤ b}.Finite := by
  by_contra! bad
  obtain ⟨l,hl⟩ := hb
  have bound : ∃ l, ∀ b, {z | f z ≤ b}.Infinite → l ≤ b := by
    refine ⟨l,fun b hb => ?_⟩
    obtain ⟨z,hz⟩ := hb.nonempty
    exact (hl z).trans hz
  obtain ⟨m,hm,least⟩ := Int.exists_least_of_bdd bound bad
  apply hm
  apply h.step
  by_contra h1
  exact (show m-1 < m by omega).not_ge (least (m-1) h1)

end Squares.One
