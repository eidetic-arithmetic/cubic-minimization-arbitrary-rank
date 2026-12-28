import Squares.DriftSearch
import Squares.Pick

/-!
Exact minimization with data in both alternatives. The falling family
returns an integer polynomial path and the bounded family returns an
actual lattice minimizer. The input index type can be Fin n for any n.
-/

namespace Squares.One.Search.Family
open Curve Filter

variable {I : Type} [Fintype I] [DecidableEq I] [Encodable I] (F : Family I)

def OptimalAt (x : ℤ) (z : I → ℤ) :=
  0 ≤ x ∧ ∀ y ≥ 0, ∀ w, F.val x z ≤ F.val y w

def Path (a s : ℤ) (v : I → Curve) :=
  (0 ≤ a ∧ 0 ≤ s) ∧ ∀ m, ∀ᶠ t in atTop, F.val (a+s*t) (fun i => v i t) < m

inductive Result : Type where
  | minimum (m x : ℤ) (z : I → ℤ) (hit : F.val x z = m) (best : F.OptimalAt x z)
  | unbounded (a s : ℤ) (v : I → Curve) (path : F.Path a s v)

omit [DecidableEq I] [Encodable I] in
theorem optimum (h : ¬F.Unbounded) : ∃ x z, F.OptimalAt x z := by
  have no : ¬ F.spec.Escapes :=
    fun e => h (F.unbounded_spec.mpr e.unbounded)
  obtain ⟨x,hx,z,hz⟩ := Problem.attained no
  exact ⟨x,z,hx,by simpa only [spec_val] using hz⟩

omit [DecidableEq I] [Encodable I] in
theorem path_exists (h : F.Unbounded) : ∃ a s v, F.Path a s v := by
  obtain ⟨a,s,ha,hs,v,hv⟩ := (Problem.unbounded_iff _).mp (F.unbounded_spec.mp h)
  refine ⟨a,s,fun i => ofPoly (v i),⟨ha,hs⟩,?_⟩
  intro m
  filter_upwards [hv m] with t ht
  rw [spec_val] at ht
  exact ht

def atPoint (x : ℤ) (z : I → ℤ) : Seek (F.OptimalAt x z) :=
  ((Seek.check (0 ≤ x)).both (F.lower (F.val x z)).positive).iff
    (by simp only [OptimalAt,Good,Low,lower_val,sub_nonneg])

def pathTrial (a s : ℤ) (v : I → Curve) : Seek (F.Path a s v) :=
  (Seek.check (0 ≤ a ∧ 0 ≤ s)).both ((F.read (k a+k s*var) v).falls)

def result : F.Result :=
  let ints := Supply.coded ℤ
  let _ : ∀ n, Encodable (ints.Idx n) := fun n => (inferInstance : Encodable (Fin (n+1)))
  let _ : ∀ n, Encodable ((ints.vec I).Idx n) :=
    fun n => (inferInstance : Encodable (I → Fin (n+1)))
  let _ : ∀ n, Encodable ((book.vec I).Idx n) :=
    fun n => (inferInstance : Encodable (I → Fin (n+1)))
  let _ := F.below
  if h : F.Unbounded then
    let a := ints.pick (fun a => ints.some fun s =>
      (book.vec I).some (F.pathTrial a s)) (F.path_exists h)
    let s := ints.pick (fun s => (book.vec I).some (F.pathTrial a.val s)) a.property
    let v := (book.vec I).pick (F.pathTrial a.val s.val) s.property
    .unbounded a.val s.val v.val v.property
  else
    let x := ints.pick (fun x => (ints.vec I).some (F.atPoint x)) (F.optimum h)
    let z := (ints.vec I).pick (F.atPoint x.val) x.property
    .minimum _ x.val z.val rfl z.property

def minimum : Option (ℤ × ℤ × (I → ℤ)) :=
  match F.result with
  | .minimum m x z _ _ => some (m,x,z)
  | .unbounded .. => none

omit [DecidableEq I] [Encodable I] in
theorem Path.unbounded {a s : ℤ} {v : I → Curve} (h : F.Path a s v) : F.Unbounded := by
  intro m
  obtain ⟨t,ht,lt⟩ := ((eventually_ge_atTop 0).and (h.2 m)).exists
  exact ⟨_,add_nonneg h.1.1 (mul_nonneg h.1.2 ht),_,lt⟩

theorem minimum_spec :
    match F.minimum with
    | none => ∀ m, ∃ x ≥ 0, ∃ z, F.val x z < m
    | some (m,x,z) => 0 ≤ x ∧ F.val x z = m ∧ ∀ y ≥ 0, ∀ w, m ≤ F.val y w := by
  unfold minimum
  cases F.result with
  | unbounded a s v h => exact h.unbounded _
  | minimum m x z e h => exact ⟨h.1,e,e ▸ h.2⟩

end Squares.One.Search.Family
