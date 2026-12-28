import Squares.Covers

/-! A single signed coordinate compared with a rational height. -/

namespace Squares.One.Search.Half
open Set Cubic
variable {N : Type}

def pack (x : ℤ) (w : N → ℤ) : Option N → ℤ
  | none => x
  | some i => w i

def level [Fintype N] (b : ℤ) : Route N (Option N) :=
  Route.ofAdd (pack b) (by
    intro z w
    funext i
    cases i <;> simp [pack])

def tail [Fintype N] (b : ℤ) : Route (Var N) (Option N) :=
  Route.ofAdd (fun z => pack (b + z .x) (fun i => z (.free i))) (by
    intro z w
    funext i
    cases i <;> simp [pack]
    ring)

variable [Fintype N]

theorem faithful (b : ℤ) : (halfSet N).InjOn (tail b).run := by
  intro v hv w hw e
  have t : v .t = w .t := (show v .t = 0 from hv.2).trans hw.2.symm
  funext i
  cases i with
  | x => exact add_left_cancel (show b+v .x = b+w .x from congrFun e none)
  | t => exact t
  | free i => exact congrFun e (some i)

theorem tail_eq (b : ℤ) :
    (tail b).run '' halfSet N = {z | b ≤ z none} := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact le_add_of_nonneg_right hw.1
  intro hz
  refine ⟨join (z none - b) 0 (fun i => z (some i)),⟨sub_nonneg.mpr hz,rfl⟩,?_⟩
  funext i
  cases i <;> simp [tail,Route.ofAdd,pack,join]

theorem level_eq (b : ℤ) :
    (level b).run '' (univ : Set (N → ℤ)) = {z | z none = b} := by
  ext z
  constructor
  · rintro ⟨w,_,rfl⟩
    rfl
  intro e
  refine ⟨fun i => z (some i),trivial,?_⟩
  funext i
  cases i
  · exact Eq.symm e
  · rfl

def region (N : Type) (bd : Bool) (c d : ℤ) : Set (Option N → ℤ) :=
  {z | accepted bd (c-d*z none)}

omit [Fintype N] in
theorem bound (c : ℤ) {d : ℤ} (hd : 0 < d) :
    {z : Option N → ℤ | -((-c)/d) ≤ z none} = region N false c d := by
  ext z
  change -((-c)/d) ≤ z none ↔ c-d*z none ≤ 0
  rw [neg_le,Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith only [h]

def plan (N : Type) [Fintype N] [DecidableEq N] (bd : Bool) (c d : ℤ) (hd : 0 < d) :
    Plan (region N bd c d) :=
  if e : bd = true then
    if ok : c = d*(c/d) then
      (Plan.whole N).move (level (c/d)) (by
        intro x _ y _ he
        exact funext fun i => congrFun he (some i)) (by
          rw [level_eq,e]
          ext z
          change z none = c/d ↔ c-d*z none = 0
          rw [sub_eq_zero]
          exact ⟨fun h => by rw [h]; exact ok,
            fun h => mul_left_cancel₀ hd.ne' (h.symm.trans ok)⟩)
    else (Plan.empty _).congr (by
      rw [e]
      symm
      apply eq_empty_of_forall_notMem
      intro z hz
      have eq : c = d*z none := sub_eq_zero.mp hz
      exact ok (by rw [eq,Int.mul_ediv_cancel_left _ hd.ne']))
  else (Plan.half N).move (tail (-((-c)/d))) (faithful _)
    (by rw [tail_eq,Bool.eq_false_iff.mpr e,bound _ hd])

end Squares.One.Search.Half
