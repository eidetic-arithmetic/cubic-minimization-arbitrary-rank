import Squares.Jump
import Squares.Condition

/-!
The integer form of the strip test. The verifiable hypotheses are scalar
equalities and inequalities. They involve a single column and its price.
-/
namespace Squares.One.Search
open Finset
variable {I : Type} [Fintype I]

def value (H : I → I → ℤ) (b : I → ℤ) (c : ℤ) (z : I → ℤ) : ℤ :=
  (∑ i, ∑ j, H i j*z i*z j) + 2*(∑ i, b i * z i) + c

def qmat (H : I → I → ℤ) (i j : I) : ℚ := H i j
def qvec (b : I → ℤ) (i : I) : ℚ := b i

theorem cast_value (H : I → I → ℤ) (b : I → ℤ) (c : ℤ) (z : I → ℤ) :
    (value H b c z : ℚ) = quad (qmat H) (qvec b) c (qvec z) := by
  simp [value,quad,bil,lin,qmat,qvec]

variable [DecidableEq I]
variable {H : I → I → ℤ} {b : I → ℤ} {c A B p : ℤ} {u : I → ℤ} {i : I}

def Test (H : I → I → ℤ) (b : I → ℤ) (i : I) (p B A : ℤ) (u : I → ℤ) :=
  (∀ j, 0 ≤ H j j) ∧ (∀ j, ∑ k, H j k*u k = if j=i then A else 0) ∧
  0 < A ∧ 0 < u i ∧ |A*p+∑ j, b j*u j| ≤ A ∧ 3 ≤ B ∧ (∑ j, H j j)*u i ≤ B*A

theorem Test.project (h : Test H b i p B A u) (y : I → ℚ) :
    bil (qmat H) y (qvec u) = (A : ℚ) * y i := by
  have e (j : I) : ∑ k, qmat H j k * y j * qvec u k =
      y j * (if j = i then (A : ℚ) else 0) := by
    have m := congrArg (fun z : ℤ => (z:ℚ)) (h.2.1 j)
    simp only [Int.cast_sum,Int.cast_mul,apply_ite (fun z : ℤ => (z:ℚ)),Int.cast_zero] at m
    rw [← m,Finset.mul_sum]
    unfold qmat qvec
    exact sum_congr rfl fun _ _ => by ring
  simp only [bil,e]
  simp [mul_comm]

theorem Test.cheaper (h : Test H b i p B A u) (hs : ∀ j k, H j k = H k j)
    (c : ℤ) (z : I → ℤ) (hz : B < |z i-p|) :
    ∃ v : I → ℤ, v i = p ∧ value H b c v < value H b c z := by
  have hw := h.project
  obtain ⟨hd,_,ha,hu,hp,hb,ht⟩ := h
  have sy : ∀ j k, qmat H j k = qmat H k j := by
    intro j k; simp only [qmat,hs j k]
  obtain ⟨v,hv,lt⟩ := jump sy (fun j => by unfold qmat; exact_mod_cast hd j)
    (qvec b) (qvec u) (c:ℚ) (A:ℚ) (B:ℚ) i p hw (by exact_mod_cast ha)
    (by unfold qvec; exact_mod_cast hu) (by unfold lin qvec; exact_mod_cast hp)
    (by exact_mod_cast hb) (by unfold qmat qvec; exact_mod_cast ht) z
    (by exact_mod_cast hz)
  exact ⟨v,hv,by exact_mod_cast (show (value H b c v:ℚ) < value H b c z by
    rw [cast_value,cast_value]; exact lt)⟩

def subcost (H : I → I → ℤ) (b : I → ℤ) (c : ℤ) (i : I) (s : ℤ) :=
  value (fun j k : Rest i => H j k) (fun j => b j+s*H i j)
    (H i i*s*s+2*b i*s+c)

theorem split_value (hs : ∀ j k, H j k = H k j) (b : I → ℤ) (c : ℤ)
    (i : I) (v : I → ℤ) : value H b c v = subcost H b c i (v i) (cut i v) := by
  have sy : ∀ j k, qmat H j k = qmat H k j := by
    intro j k; simp only [qmat,hs j k]
  have h := quad_split (qmat H) sy (qvec b) (qvec v) i
  unfold subcost
  apply Int.cast_injective (α := ℚ)
  rw [cast_value,cast_value]
  simp only [quad,bil,lin,qmat,qvec,cut,Int.cast_add,Int.cast_mul,Int.cast_ofNat] at h ⊢
  linarith only [h]

theorem strip (hs : ∀ j k, H j k = H k j) (hb : 0 ≤ B)
    (pivot : (b i = 0 ∧ ∀ j, H i j = 0) ∨ Test H b i p B A u)
    (bound : ∀ k : ℤ, |k| ≤ B → ∀ y, 0 ≤ subcost H b c i (p+k) y)
    (z : I → ℤ) : 0 ≤ value H b c z := by
  have small (v : I → ℤ) (hv : |v i-p| ≤ B) : 0 ≤ value H b c v := by
    rw [split_value hs b c i v]
    simpa only [add_sub_cancel] using bound _ hv (cut i v)
  rcases pivot with ⟨hbi,hH⟩|ht
  · rw [split_value hs b c i z]
    simpa only [subcost,hbi,hH,mul_zero,zero_mul,add_zero] using bound 0 (by simpa) (cut i z)
  rcases le_or_gt |z i-p| B with h|h
  · exact small z h
  obtain ⟨v,hv,lt⟩ := ht.cheaper hs c z h
  exact (small v (by simpa [hv])).trans lt.le

end Squares.One.Search
