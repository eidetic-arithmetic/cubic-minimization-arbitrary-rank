import CubicProjection

/-! A Kronecker argument for the return signs. The line can have a
nonstandard direction. The real functions here may be any continuous
functions having the indicated transfer property. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Kronecker

open Filter
variable {ι : Type} {q v m u x : Space ι} {i : ι} {P : Op ι} {g : Space ι → ℝ*}

def Approximates (P : Op ι) (q v : Space ι) : Prop :=
  ∀ t, Std t → ∃ m x : Space ι, ∃ s : ℝ*, HIntV m ∧ NearV (m + P x + s • q) (t • v)

theorem rounded {t : ℝ*} (ht : Std t) (hw : TinyV x) (ha : NearV ((x i)⁻¹ • x) v) :
    ∃ n : ℝ*, HInt n ∧ NearV (n • x) (t • v) := by
  obtain ⟨n,hn,hb⟩ := hint_floor (t / x i)
  have he : TinyV ((t / x i - n) • x) := fun j => Near.mul_zero hb (hw j)
  have he' : NearV ((t / x i) • x) (t • v) := by
    rw [div_eq_mul_inv, mul_smul]; exact ha.smul ht.near
  refine ⟨n,hn,?_⟩
  simpa only [sub_smul, sub_sub_cancel, sub_zero] using he'.sub he

theorem from_line {q : Space ι} (ha : NearV (((q - P q) i)⁻¹ • (q - P q)) v) :
    Approximates P q v := by
  intro t ht
  let s := t * ((q - P q) i)⁻¹
  refine ⟨0, -(s • q), s, HIntV.zero, ?_⟩
  rw [zero_add, map_neg, map_smul, neg_add_eq_sub, ← smul_sub]
  dsimp only [s]
  rw [mul_smul]
  exact ha.smul ht.near

theorem from_period (hm : HIntV m) (hw : TinyV (m - P u))
    (ha : NearV (((m - P u) i)⁻¹ • (m - P u)) v) :
    Approximates P q v := by
  intro t ht
  obtain ⟨n,hn,he⟩ := rounded ht hw ha
  refine ⟨n • m, -(n • u), 0, hm.smul hn, ?_⟩
  rw [zero_smul, add_zero, map_neg, map_smul, ← sub_eq_add_neg, ← smul_sub]
  exact he

theorem raise [Fintype ι] (hP : StdMap P) (hq : Generic q) (hi : ¬Fixed P i) :
    ∃ j, ∃ v : Space ι, StdV v ∧ Approximates P q v ∧
      (missing (extend P j v)).card < (missing P).card := by
  by_cases h : P q = q
  · obtain ⟨m,u,hm,hn,hw,hz⟩ := tiny_period hP hq h hi
    obtain ⟨j,v,hj,hv,he,hj'⟩ := normalize_nonzero hn
    exact ⟨j,v,hv.std,from_period hm hw hv,smaller (fun hf => hj (hz j hf)) he
      (fun k hk => hj' k (hz k hk))⟩
  · obtain ⟨j,v,hj,hv,he,hj'⟩ := normalize_nonzero (sub_ne_zero.mpr (Ne.symm h))
    have hz (k) (hk : Fixed P k) : (q - P q) k = 0 := sub_eq_zero.mpr (hk q).symm
    exact ⟨j,v,hv.std,from_line hv,smaller (fun hf => hj (hz j hf)) he
      (fun k hk => hj' k (hz k hk))⟩

structure Test (g : Space ι → ℝ*) (q : Space ι) : Prop where
  transfer : ∀ ⦃u x⦄, TrackV u x → Track (fun n => g (u n)) (g x)
  continuous : ∀ ⦃x y⦄, NearV x y → Near (g x) (g y)
  invariant : ∀ x (t : ℝ*), g (x + t • q) = g x
  lattice : ∀ ⦃m⦄, HIntV m → 0 ≤ g m

def Positive (g : Space ι → ℝ*) (P : Op ι) : Prop :=
  ∀ ⦃m⦄, HIntV m → ∀ x, 0 ≤ g (m + P x)

variable [Fintype ι]

theorem Test.promote (hg : Test g q) (hP : StdMap P)
    (h : ∀ ⦃m⦄, ZedV m → ∀ ⦃x⦄, StdV x → 0 ≤ g (m + P x)) : Positive g P := by
  intro m hm x
  obtain ⟨u,hu,hu'⟩ := hm.track
  obtain ⟨w,hw⟩ := trackV x
  apply (hg.transfer (hu.add (hP.onTrack hw))).nonneg.mpr
  exact Eventually.of_forall fun n => h (hu' n) (hw.std n)

theorem Test.extend (hg : Test g q) (hP : StdMap P) (h : Positive g P)
    (hv : StdV v) (ha : Approximates P q v) (i : ι) :
    Positive g (extend P i v) := by
  apply hg.promote (std_extend hP hv)
  intro m hm x hx
  obtain ⟨k,u,t,hk,hn⟩ := ha _ ((hx i).sub (hP hx i))
  rw [extend_apply, ← add_assoc]
  apply (hg.continuous ((hm.std.add (hP hx)).near.add hn)).nonneg
  rw [← add_assoc, hg.invariant, add_add_add_comm, ← map_add]
  exact h (hm.hint.add hk) _

theorem Test.finish {P : Op ι} (hg : Test g q) (hq : Generic q)
    (hP : StdMap P) (h : Positive g P) : ∀ x, 0 ≤ g x := by
  by_cases he : ∀ i, Fixed P i
  · intro x
    have hx : P x = x := funext fun i => he i x
    simpa [hx] using h HIntV.zero x
  obtain ⟨i,hi⟩ := not_forall.mp he
  obtain ⟨j,v,hv,ha,hs⟩ := raise hP hq hi
  exact Test.finish hg hq (std_extend hP hv) (hg.extend hP h hv ha j)
termination_by (missing P).card
decreasing_by exact hs

theorem Test.global (hg : Test g q) (hq : Generic q) : ∀ x, 0 ≤ g x :=
  hg.finish hq StdMap.zero (fun _ hm _ => by simpa using hg.lattice hm)

#print axioms Test.global
end CubicMin.Kronecker
