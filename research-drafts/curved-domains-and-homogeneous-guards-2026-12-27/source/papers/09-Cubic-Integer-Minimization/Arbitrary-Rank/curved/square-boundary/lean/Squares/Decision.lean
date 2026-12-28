import Squares.Fast

/-!
A uniform, executable Lean decision procedure for the universal lower
bound of a one-parameter family of integer quadratics. The recursion in
a positive trial is on the number of variables. The final search stops
because every family has either a finite certificate or a negative point.
-/
namespace Squares.One.Search.Family
open Curve Filter
variable {I : Type} [Fintype I] [DecidableEq I] (F : Family I)

def Cert :=
  ∃ M : ℤ, 0 ≤ M ∧ F.Layers M ∧
    ∀ x : Set.Ico 0 M, ∃ N, (F.onLine (k x)).Layers N

theorem cert_iff [Nonempty I] : F.Cert ↔ F.Good := by
  constructor
  · rintro ⟨M,_,tail,early⟩ x hx z
    rcases lt_or_ge x M with h|h
    · obtain ⟨N,hn⟩ := early ⟨x,hx,h⟩
      exact hn.sound _ N le_rfl z
    exact tail.sound _ _ h z
  intro h
  have e := (eventually_ge_atTop 0).mono h
  obtain ⟨M,hm,main⟩ := ((eventually_ge_atTop 0).and (F.layers_late e)).exists
  refine ⟨M,hm,main,fun x => ?_⟩
  exact ((F.onLine (k x)).layers_late (Eventually.of_forall fun _ =>
    h x x.property.1)).exists

/-- Give an inexpensive sufficient test the first opportunity. The slower
fallback still receives arbitrarily large trial numbers. -/
def first {P Q : Prop} (cheap : Seek P) (ok : P → Q) (fallback : Seek Q) : Seek Q where
  trial n := cheap.trial n || fallback.trial (n/32)
  safe n h := (Bool.or_eq_true_iff.mp h).elim (fun e => ok (cheap.safe n e))
    (fallback.safe _)
  live h := by
    obtain ⟨M,hM⟩ := eventually_atTop.mp (fallback.live h)
    filter_upwards [eventually_ge_atTop (32*M)] with n hn
    exact Bool.or_eq_true_iff.mpr (.inr (hM _ (by omega)))

def Simple :=
  let B : ℤ := 3 + Fintype.card I
  ∃ (i : I) (b : Bool), let p := if b then F.guess i else k 0
    F.Gate i B (F.G i i) p (fun j => if i = j then k 1 else k 0) ∧
      ∀ j : Set.Icc (-B) B, (F.pin i (p+k j)).Good

theorem simple_good (h : F.Simple) : F.Good := by
  obtain ⟨i,b,g,s⟩ := h
  exact Reduce.sound _ ⟨i,_,_,_,_,by exact show (0:ℤ) ≤ 3 + Fintype.card I by omega,g,s⟩

def simpleTrial (smaller : ∀ i : I, ∀ G : Family (Rest i), Seek G.Good) : Seek F.Simple :=
  let B : ℤ := 3 + Fintype.card I
  Seek.any fun i => Seek.any fun b : Bool =>
    let p := if b then F.guess i else k 0
    (F.seekGate i B (F.G i i) p (fun j => if i = j then k 1 else k 0)).both
      (Seek.all fun j : Set.Icc (-B) B => smaller i (F.pin i (p+k j)))

def direct (smaller : ∀ i : I, ∀ G : Family (Rest i), Seek G.Good) : Seek F.Good →
    Seek F.Good :=
  let fast := (Supply.coded ℕ).some fun M =>
    ((F.onLine (k M+var)).simpleTrial smaller).both
      (Seek.all fun j : Fin M => (F.onLine (k j.val)).simpleTrial smaller)
  first fast (by
    rintro ⟨M,tail,prior⟩ x hx z
    rcases le_or_gt (M:ℤ) x with h|h
    · have ht := simple_good _ tail (x-M) (by omega) z
      simpa only [onLine_val,plus_run,k_run,var_run,add_sub_cancel] using ht
    have he := simple_good _ (prior ⟨x.toNat,by omega⟩) 0 le_rfl z
    simpa [hx] using he)

def step [Nonempty I] (smaller : ∀ i : I, ∀ G : Family (Rest i), Seek G.Good) :
    Seek F.Good :=
  F.direct smaller <| ((Supply.coded ℤ).some fun M => (Seek.check (0 ≤ M)).both
    ((F.seekLayers smaller M).both (Seek.all fun x : Set.Ico 0 M =>
      (Supply.coded ℤ).some fun N => (F.onLine (k x)).seekLayers smaller N))).iff F.cert_iff

def positive {I : Type} [Fintype I] [DecidableEq I] (F : Family I) : Seek F.Good :=
  if h : ∃ _i : I, True then
    have : Nonempty I := ⟨h.choose⟩
    F.fast (F.step (fun _ G => positive G))
  else
    F.c.ray.iff (by
      have : IsEmpty I := ⟨fun i => h ⟨i,trivial⟩⟩
      simp [Good,Low,val,value])
termination_by Fintype.card I
decreasing_by
  rename_i i
  exact Fintype.card_subtype_lt (x := i) (by simp)

def negative : Seek (¬F.Good) :=
  ((Supply.coded ℤ).some fun x => (Seek.check (0 ≤ x)).both
    (((Supply.coded ℤ).vec I).some fun z => Seek.check (F.val x z < 0))).iff
    (by simp [Good,Low])

def decision : Decidable F.Good := F.positive.decideBy F.negative

def lower (m : ℤ) : Family I := {F with c := F.c-k m}

omit [DecidableEq I] in
theorem lower_val (m x : ℤ) (z : I → ℤ) : (F.lower m).val x z = F.val x z - m := by
  simp only [val,value,priceAt,row,lower,sub_run,k_run]
  ring

def threshold (m : ℤ) : Decidable (∃ x ≥ 0, ∃ z, F.val x z ≤ m) :=
  let _ := (F.lower (m+1)).decision
  decidable_of_iff (¬(F.lower (m+1)).Good) (by
    simp only [Good,Low,lower_val,sub_nonneg,not_forall,not_le,Int.lt_add_one_iff,
      exists_prop])

theorem threshold_exact (m : ℤ) :
    @decide _ (F.threshold m) = true ↔ ∃ x ≥ 0, ∃ z, F.val x z ≤ m :=
  @decide_eq_true_iff _ (F.threshold m)

end Squares.One.Search.Family
