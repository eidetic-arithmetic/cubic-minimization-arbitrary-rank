import Squares.Window

/-!
A single rational displacement removes a coordinate outside a finite strip.
There is no hypothesis that the form is definite, or even semidefinite.
Only the diagonal entries must be nonnegative for this version.
-/

namespace Squares.One.Search
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

theorem pinned {f : (I → ℚ) → ℚ} {d : I → ℚ} (hf : Axis f d)
    (hd : ∀ j, 0 ≤ d j) (x : I → ℚ) (i : I) (p : ℤ) (hi : x i = p) :
    ∃ z : I → ℤ, z i = p ∧ f (fun j => z j) ≤ f x + (∑ j, d j) / 4 := by
  obtain ⟨y,done,fresh,h⟩ := round_some hf 0 x (univ.erase i)
  have hit : y i = p := (fresh i (notMem_erase i _)).trans hi
  have : ∀ j, ∃ z : ℤ, y j = z := by
    intro j
    by_cases e : j = i
    · exact ⟨p,by rw [e,hit]⟩
    simpa using done j (mem_erase.mpr ⟨e,mem_univ _⟩)
  choose z hz using this
  refine ⟨z,by exact_mod_cast ((hz i).symm.trans hit),?_⟩
  rw [← funext hz]
  refine h.trans (add_le_add_right ?_ _)
  rw [le_div_iff₀ (by norm_num : (0 : ℚ)<4),sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ) (fun j _ _ => hd j))
  apply sum_le_sum
  intro j _
  have aux := mul_nonneg (hd j) (sq_nonneg (2*Int.fract (x j-(0:I → ℚ) j)-1))
  unfold loss
  linarith only [aux]

omit [DecidableEq I] in
theorem move {H : I → I → ℚ} (hs : ∀ i j, H i j = H j i)
    (b u z : I → ℚ) (c r A : ℚ) (i : I) (hw : ∀ y, bil H y u = A * y i) :
    quad H b c (fun j => z j + r*u j) =
      quad H b c z + 2*r*(A*z i + lin b u) + r^2*A*u i := by
  have e := bil_shift H u (-z) u (-z) r
  have es : shift r u (-z) = fun j => z j + r*u j := by
    funext j; simp [shift,add_comm]
  rw [es,bil_comm hs u (-z), hw, hw] at e
  have n : bil H (-z) (-z) = bil H z z := by simp [bil]
  have l : lin b (fun j => z j + r*u j) = lin b z + r * lin b u := by
    simp only [lin,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [n,Pi.neg_apply] at e
  unfold quad
  rw [e,l]
  ring

theorem jump_gap {A W D X L B : ℚ} (ha : 0 < A) (hw : 0 < W)
    (hl : |L| ≤ A) (hb : 3 ≤ B) (hr : D*W ≤ B*A) (hx : B < |X|) :
    2*(-X/W)*(A*X+L)+(-X/W)^2*A*W + D/4 < 0 := by
  have h : 0 < |X| := by linarith
  have cross : -X*L ≤ |X| *A := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left hl h.le
  have slack : B*A < (X^2 - 2*|X|)*A := by
    have m := mul_lt_mul_of_pos_right (show 3 < |X| by linarith) h
    rw [← sq,sq_abs] at m
    exact mul_lt_mul_of_pos_right (by linarith) ha
  have n : 0 < B*A := mul_pos (by linarith) ha
  field_simp
  linarith


theorem jump {H : I → I → ℚ} (hs : ∀ i j, H i j = H j i)
    (hd : ∀ i, 0 ≤ H i i) (b u : I → ℚ) (c A B : ℚ) (i : I) (p : ℤ)
    (hw : ∀ y, bil H y u = A * y i) (ha : 0 < A) (hu : 0 < u i)
    (hP : |A*p+lin b u| ≤ A) (hb : 3 ≤ B) (ht : (∑ j, H j j)*u i ≤ B*A)
    (z : I → ℤ) (hz : B < |(z i:ℚ)-p|) :
    ∃ v : I → ℤ, v i = p ∧
      quad H b c (fun j => v j) < quad H b c (fun j => z j) := by
  let X := (z i:ℚ)-p
  let r := -X / u i
  let x := fun j => (z j : ℚ)
  have target : x i + r*u i = p := by
    unfold r X x
    rw [div_mul_cancel₀ _ hu.ne']
    ring
  obtain ⟨v,hv,h⟩ := pinned (on_axis H b c) hd (fun j => x j + r*u j) i p target
  refine ⟨v,hv,h.trans_lt ?_⟩
  rw [move hs b u x c r A i hw]
  have g := jump_gap ha hu hP hb ht hz
  change 2*r*(A*X+(A*p+lin b u))+r^2*A*u i+_ < 0 at g
  rw [show A*X+(A*p+lin b u) = A*x i+lin b u by unfold X x; ring] at g
  change quad H b c x + _ + _ + _ < quad H b c x
  linarith only [g]

end Squares.One.Search
