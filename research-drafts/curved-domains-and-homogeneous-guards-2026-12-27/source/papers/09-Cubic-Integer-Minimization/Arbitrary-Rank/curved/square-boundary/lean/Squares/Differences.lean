import Squares.Table
import Squares.Division

/-!
Integer sign tests by forward differences. No bound on the roots is
required in the executable code. The same test also semidecides a sign
that holds just on a tail.
-/

namespace Squares.One.Search
open Filter Polynomial
variable {d : ℕ} {f : ℤ → ℤ}

def diff (f : ℤ → ℤ) (x : ℤ) := f (x+1)-f x

theorem Has.drop (h : Has (d+1) f) : Has d (diff f) := by
  obtain ⟨p,hp,ep⟩ := h
  refine ⟨taylor 1 p - p,?_,fun x => by simp [diff,ep,taylor_apply]⟩
  have w : (taylor 1 p - p).natDegree ≤ d+1 :=
    natDegree_sub_le _ _ |>.trans (by simpa using hp)
  refine natDegree_le_pred w ?_
  rw [coeff_sub,sub_eq_zero]
  rcases hp.eq_or_lt with eq|lt
  · rw [← eq]; exact coeff_taylor_natDegree _ _
  rw [coeff_eq_zero_of_natDegree_lt (by simpa using lt),coeff_eq_zero_of_natDegree_lt lt]

theorem Has.constant (h : Has 0 f) (x y : ℤ) : f x = f y := by
  obtain ⟨p,hp,ep⟩ := h
  rw [ep,ep,eq_C_of_natDegree_le_zero hp,eval_C,eval_C]

theorem Has.diff_late (h : Has (d+1) f) (hf : ∀ᶠ x in atTop, 0 ≤ f x) :
    ∀ᶠ x in atTop, 0 ≤ diff f x := by
  obtain ⟨p,_,ep⟩ := h.drop
  obtain ⟨flag,hflag⟩ := eventually_negative p
  cases flag
  · filter_upwards [hflag] with x hx
    exact le_of_not_gt (by rw [ep]; simp [hx])
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hf.and hflag)
  let V (y : ℤ) := ∃ x ≥ M, f x = y
  have bound : ∃ m, ∀ y, V y → m ≤ y := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (hM x hx).1
  obtain ⟨_,⟨x,hx,rfl⟩,lo⟩ := Int.exists_least_of_bdd bound ⟨_,M,le_rfl,rfl⟩
  have neg : diff f x < 0 := by rw [ep]; exact (hM _ hx).2.mpr rfl
  exact False.elim ((sub_neg.mp neg).not_ge (lo _ ⟨x+1,by omega,rfl⟩))

def signTrial : ℕ → (ℤ → ℤ) → ℤ → Bool
  | 0, f, x => decide (0 ≤ f x)
  | d+1, f, x => decide (0 ≤ f x) && signTrial d (diff f) x

theorem table_eq (d : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    table d f x = signTrial d f x := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [table_step,ih]
    rfl

theorem Has.sign (h : Has d f) (x : ℤ) (ok : signTrial d f x = true) :
    ∀ y ≥ x, 0 ≤ f y := by
  induction d generalizing f with
  | zero =>
    intro y _
    rw [h.constant y x]
    exact of_decide_eq_true ok
  | succ d ih =>
    obtain ⟨base,step⟩ := Bool.and_eq_true_iff.mp ok
    have inc := ih h.drop step
    have hn (n : ℕ) : 0 ≤ f (x+n) := by
      induction n with
      | zero => simp; exact of_decide_eq_true base
      | succ k h' =>
        rw [Nat.cast_succ,← add_assoc]
        exact h'.trans (sub_nonneg.mp (inc (x+k) (by omega)))
    intro y hy
    simpa only [show x+((y-x).toNat:ℤ) = y by omega] using hn (y-x).toNat

theorem Has.live (h : Has d f) (hf : ∀ᶠ x in atTop, 0 ≤ f x) :
    ∀ᶠ x in atTop, signTrial d f x = true := by
  induction d generalizing f with
  | zero => exact hf.mono fun _ e => decide_eq_true e
  | succ d ih =>
    filter_upwards [hf,ih h.drop (h.diff_late hf)] with _ a b
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true a,b⟩

namespace Curve

def tail (a : Curve) : Seek (∀ᶠ x in atTop, 0 ≤ a x) where
  trial n := table a.deg a n
  safe n h := (eventually_ge_atTop (n : ℤ)).mono (a.ok.sign n (by rwa [← table_eq]))
  live h := by
    obtain ⟨M,hM⟩ := eventually_atTop.mp (a.ok.live h)
    exact (eventually_ge_atTop M.toNat).mono fun n hn => by rw [table_eq]; exact hM n (by omega)

def ray (a : Curve) : Seek (∀ x ≥ 0, 0 ≤ a x) where
  trial n := table a.deg a n && decide (∀ i : Fin n, 0 ≤ a i.val)
  safe n h := by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    rw [table_eq] at h1
    intro x hx
    rcases le_or_gt (n:ℤ) x with hn|hn
    · exact a.ok.sign n h1 x hn
    have g := (of_decide_eq_true h2) ⟨x.toNat,by omega⟩
    simpa [hx] using g
  live h := by
    filter_upwards [a.tail.live ((eventually_ge_atTop 0).mono h)] with n hn
    exact Bool.and_eq_true_iff.mpr ⟨hn,decide_eq_true fun i => h _ (by omega)⟩

def le (a b : Curve) : Seek (∀ x ≥ 0, a x ≤ b x) :=
  (b-a).ray.iff (by simp only [sub_run,sub_nonneg])

def lt (a b : Curve) : Seek (∀ x ≥ 0, a x < b x) :=
  ((a+k 1).le b).iff (by simp only [plus_run,k_run,Int.add_one_le_iff])

def eq (a b : Curve) : Seek (∀ x : ℤ, a x = b x) :=
  ((a.le b).both (b.le a)).iff (by
    constructor
    · rintro ⟨ab,ba⟩
      obtain ⟨p,_,ep⟩ := a.ok
      obtain ⟨q,_,eq⟩ := b.ok
      have e : p = q := Polynomial.eq_of_infinite_eval_eq _ _
        ((Set.Ici_infinite (0 : ℤ)).mono fun x hx => by
          change eval x p = eval x q
          rw [← ep,← eq]; exact le_antisymm (ab x hx) (ba x hx))
      intro x
      rw [ep,eq,e]
    intro e
    exact ⟨fun x _ => (e x).le,fun x _ => (e x).ge⟩)

end Curve
end Squares.One.Search
