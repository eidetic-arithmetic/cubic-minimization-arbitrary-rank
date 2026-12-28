import Squares.Cost

/-!
A finite test for the pure cubic. Its vanishing is exactly what permits
quadratic slices on the free lattice. If it fails, every nonempty base
region already admits polynomial descent.
-/

namespace Squares.One.Search
open Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]

theorem four_grid {f : (I → ℤ) → ℤ}
    (line : ∀ v i, Has 3 (fun x => f (Function.update v i x)))
    (h : ∀ v : I → Fin 4, f (fun i => (v i).val) = 0) (v : I → ℤ) : f v = 0 := by
  suffices e : ∀ S : Finset I, ∀ v : I → ℤ, (∀ i ∉ S, 0 ≤ v i ∧ v i < 4) → f v = 0 from
    e Finset.univ v (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z hz
    have b (i) := hz i (by simp)
    let u : I → Fin 4 := fun i => ⟨(z i).toNat,by have := b i; omega⟩
    have e : (fun i => ((u i).val : ℤ)) = z := by
      funext i
      exact Int.toNat_of_nonneg (b i).1
    rw [← e]
    exact h u
  | @insert i S hi ih =>
    intro z hz
    obtain ⟨p,hp,ep⟩ := line z i
    have zero : p = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
        (f := fun k : Fin 4 => (k.val:ℤ)) (by
          intro x y e
          exact Fin.ext (Int.ofNat_inj.mp e))
      · intro k
        rw [← ep]
        apply ih
        intro j hj
        by_cases e : j=i
        · subst j
          simp only [Function.update_self]
          omega
        rw [Function.update_of_ne e]
        exact hz j (by simp [hj,e])
      simp only [Fintype.card_fin]
      omega
    simpa [zero] using ep (z i)

namespace Cost
open Cubic Curve
abbrev Input (I : Type) := Cost (Var I)
variable (F : Input I)

def base (F : Input I) : Objective I := fun x t v => F (join x t v)

def top (z : I → ℤ) :=
  F.base 0 0 ((3:ℤ) • z) - 3*F.base 0 0 ((2:ℤ) • z) +
    3*F.base 0 0 z - F.base 0 0 0

omit [Fintype I] [DecidableEq I] in
theorem split : Split F.base := by
  obtain ⟨p,hp,ep⟩ := F.valid
  have e : F.base = Cubic.read p := by funext x t v; exact ep _
  rw [e]
  exact Cubic.split p hp

omit [Fintype I] [DecidableEq I] in
theorem top_eq {g : Objective I} {u : (I → ℤ) → ℤ} (h : Core g)
    (hu : ∀ k : ℤ, ∀ v, u (k • v) = k^3*u v)
    (e : ∀ x t v, F.base x t v = g x t v + u v) (v : I → ℤ) : F.top v = 6*u v := by
  obtain ⟨a,b,c,hl⟩ := h.line 0 0 v
  have g0 : g 0 0 0 = c := by simpa using hl 0
  have g1 : g 0 0 v = a+b+c := by simpa using hl 1
  have zero : u 0 = 0 := by simpa using hu 0 v
  simp only [top,e,hu,hl,g0,g1,zero]
  ring

omit [Fintype I] [DecidableEq I] in
theorem core_iff : Core F.base ↔ ∀ v, F.top v = 0 := by
  constructor
  · intro h v
    simpa using F.top_eq (u := fun _ => 0) h (by simp) (by simp) v
  intro h
  obtain ⟨g,u,hg,hu,eq⟩ := F.split
  have e : F.base = g := by
    funext x t v
    have n := F.top_eq hg hu eq v
    rw [h] at n
    rw [eq]; omega
  rwa [e]

omit [Fintype I] in
theorem line_top (v : I → ℤ) (i : I) :
    Has 3 (fun x => F.top (Function.update v i x)) := by
  let w (m : ℤ) := fun j => if j=i then k m * var else k (m*v j)
  have step (m : ℤ) :
      Has 3 (fun x => F.base 0 0 (m • Function.update v i x)) := by
    have t := F.has_path (join (k 0) (k 0) (w m)) (D := 1) (by
      intro j
      cases j with
      | x | t => exact Nat.zero_le _
      | free j =>
        by_cases e : j=i <;> simp only [join,w,e,↓reduceIte] <;>
          first | exact Nat.zero_le _ | exact le_rfl)
    have e (x : ℤ) : (fun j => join (k 0) (k 0) (w m) j x) =
        join 0 0 (m • Function.update v i x) := by
      funext j
      cases j with
      | x | t => rfl
      | free j => by_cases hj : j=i <;> simp [w,hj,join]
    simpa only [e,mul_one,base] using t
  obtain ⟨a,ha,ea⟩ := step 3
  obtain ⟨b,hb,eb⟩ := step 2
  obtain ⟨c,hc,ec⟩ := step 1
  simp only [one_smul] at ec
  refine ⟨a-C 3*b+C 3*c-C (F.base 0 0 0),?_,fun x => ?_⟩
  · refine (natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
        (max_le ha ((natDegree_C_mul_le _ _).trans hb)))
        ((natDegree_C_mul_le _ _).trans hc))) (by simp))
  simp only [top,ea,eb,ec,eval_sub,eval_add,eval_mul,eval_C]

def core : Decidable (Core F.base) :=
  decidable_of_iff (∀ v : I → Fin 4, F.top (fun i => (v i).val) = 0)
    (F.core_iff.trans ⟨fun h _ => h _,four_grid F.line_top⟩).symm

end Cost
end Squares.One.Search
