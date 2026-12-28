import Squares.Decision

/-!
An integral polynomial tends to minus infinity exactly when twice its
value is eventually at most minus its argument. This gives a single
finite-difference trial for descent, without computing a leading term.
-/

namespace Squares.One.Search
open Polynomial Filter Curve

theorem step_bound {f : ℤ → ℤ} {N c : ℤ} (h : ∀ x ≥ N, f (x+1) ≤ f x+c) :
    ∀ x ≥ N, f x ≤ f N+(x-N)*c := by
  have hi (n : ℕ) : f (N+n) ≤ f N + (n:ℤ)*c := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [Nat.cast_succ,← add_assoc]
      linarith only [h (N+n) (by omega),hn]
  intro x hx
  simpa [max_eq_left (sub_nonneg.mpr hx)] using hi (x-N).toNat

theorem linear_drop (p : ℤ[X]) :
    Drops p ↔ ∀ᶠ x in atTop, 2*eval x p ≤ -x := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := eventually_negative (taylor 1 p - p)
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    have u (x : ℤ) (hx : N ≤ x) : eval (x+1) p < eval x p ↔ e = true := by
      simpa [taylor_apply] using hN x hx
    cases e
    · obtain ⟨x,hx,hlo⟩ := ((eventually_ge_atTop N).and (h (eval N p))).exists
      have b := step_bound (N := N) (f := fun x => -eval x p) (c := 0)
        (fun y hy => by simpa using not_lt.mp (mt (u y hy).mp (by decide))) _ hx
      omega
    · have b := step_bound (N := N) (f := fun x => eval x p) (c := -1)
        (fun y hy => by have := (u y hy).mpr rfl; omega)
      filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2*(N+eval N p))] with x hx h'
      have := b _ hx
      omega
  intro h m
  filter_upwards [h,eventually_gt_atTop (-2*m)] with x hx h'
  omega

def Curve.falls (a : Curve) : Seek (∀ m, ∀ᶠ t in atTop, a t < m) :=
  ((-var - k 2*a).tail).iff (by
    have h := linear_drop a.poly
    simpa only [Drops,eval_poly,sub_run,minus_run,var_run,k_run,prod_run,sub_nonneg] using h.symm)

namespace Family
variable {I : Type} [Fintype I] [DecidableEq I] (F : Family I)

def Unbounded := ∀ m, ∃ x ≥ 0, ∃ z, F.val x z < m

omit [DecidableEq I] in
theorem unbounded_spec : F.Unbounded ↔ F.spec.Unbounded := by
  simp only [Unbounded,Problem.Unbounded,spec_val]

def descent : Seek F.Unbounded :=
  ((Supply.coded ℤ).some fun a => (Supply.coded ℤ).some fun s =>
    (Seek.check (0 ≤ a ∧ 0 ≤ s)).both ((book.vec I).some fun v =>
      (F.read (k a+k s*var) v).falls)).iff (by
    rw [unbounded_spec,Problem.unbounded_iff]
    constructor
    · rintro ⟨a,s,⟨ha,hs⟩,v,hv⟩
      refine ⟨a,s,ha,hs,fun i => (v i).poly,?_⟩
      intro m
      filter_upwards [hv m] with t ht
      have e : evalVec t (fun i => (v i).poly) = fun i => v i t :=
        funext fun i => eval_poly _ _
      rw [spec_val,e]
      exact ht
    rintro ⟨a,s,ha,hs,v,hv⟩
    refine ⟨a,s,⟨ha,hs⟩,fun i => ofPoly (v i),?_⟩
    intro m
    filter_upwards [hv m] with t ht
    rw [spec_val] at ht
    exact ht)

def floorSearch : Seek (¬F.Unbounded) :=
  ((Supply.coded ℤ).some fun m => (F.lower m).positive).iff (by
    simp only [Unbounded,Good,Low,lower_val,sub_nonneg,not_forall,not_exists,not_and,not_lt])

def below : Decidable F.Unbounded := F.descent.decideBy F.floorSearch

end Family
end Squares.One.Search
