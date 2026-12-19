import CubicRecurrence

/-! A rational obstruction to density is a rational functional killing
the translation line. We work with linear maps to record already fixed
coordinates. They need not be idempotents. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter

abbrev MapV (ι κ : Type) := Space ι →ₗ[ℝ*] Space κ
abbrev Op (ι : Type) := MapV ι ι

variable {ι κ : Type} {P : MapV ι κ} {u : ℕ → Space ι} {q x v : Space ι}

def coord (i : ι) : Form ι := LinearMap.proj i
@[simp] theorem coord_apply (i : ι) (x : Space ι) : coord i x = x i := rfl

def StdMap (P : MapV ι κ) : Prop := ∀ ⦃x⦄, StdV x → StdV (P x)

theorem StdMap.row (h : StdMap P) (j : κ) : StdL ((coord j).comp P) :=
  fun _ hx => h hx j
theorem StdMap.onTrack [Fintype ι] (h : StdMap P) (hu : TrackV u x) :
    TrackV (fun n => P (u n)) (P x) := fun j => (h.row j).onTrack hu
theorem StdMap.eval [Fintype ι] (h : StdMap P) (hx : NearV x v) :
    NearV (P x) (P v) := fun j => (h.row j).eval hx
theorem StdMap.zero : StdMap (0 : MapV ι κ) := fun _ _ => StdV.zero

variable [Fintype ι]

def Generic (q : Space ι) : Prop :=
  ∀ ⦃l : Form ι⦄, RatL l → l q = 0 → ∀ x, l x = 0

def Free (x : Space ι) : Prop :=
  ∀ ⦃l : Form ι⦄, RatL l → Lim (l x) → ∀ v, l v = 0

theorem Free.shift (hx : Free x) (hv : LimV v) : Generic (x - v) := by
  intro l hl he
  apply hx hl
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact (hl.std.eval hv.near).lim

theorem Free.generic (hx : Free x) : Generic x := by
  intro l hl he
  exact hx hl (by rw [he]; exact Lim.zero)

theorem normalize_nonzero (hx : x ≠ 0) :
    ∃ i : ι, ∃ a : Space ι, x i ≠ 0 ∧ NearV ((x i)⁻¹ • x) a ∧ a i = 1 ∧
      ∀ j, x j = 0 → a j = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  obtain ⟨i,-,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    ⟨j,Finset.mem_univ j⟩
  have hp : 0 < |x i| := lt_of_lt_of_le (abs_pos.mpr hj) (hi j (Finset.mem_univ j))
  have hn := abs_pos.mp hp
  have hw : LimV ((x i)⁻¹ • x) := by
    intro k
    apply Lim.one.of_abs_le
    change |(x i)⁻¹ * x k| ≤ 1
    rw [← div_eq_inv_mul, abs_div, div_le_iff₀ hp, one_mul]
    exact hi k (Finset.mem_univ k)
  refine ⟨i,_,hn,hw.near,?_,?_⟩
  · simp [shV, inv_mul_cancel₀ hn, sh]
  · intro j hj
    simp [shV,hj,sh]

namespace Kronecker
variable {P : Op ι} {i : ι}

def Fixed (P : Op ι) (i : ι) : Prop := ∀ x, (P x) i = x i

open Classical in
def missing (P : Op ι) : Finset ι := Finset.univ.filter fun i => ¬Fixed P i

@[simp] theorem mem_missing : i ∈ missing P ↔ ¬Fixed P i := by
  classical
  simp [missing]

def extend (P : Op ι) (i : ι) (v : Space ι) : Op ι :=
  P + (coord i - (coord i).comp P).smulRight v

omit [Fintype ι] in
theorem extend_apply (P : Op ι) (i : ι) (v x : Space ι) :
    extend P i v x = P x + (x i - P x i) • v := rfl

omit [Fintype ι] in
theorem std_extend (hP : StdMap P) (hv : StdV v) :
    StdMap (extend P i v) := fun _ hx =>
  (hP hx).add (hv.smul ((hx i).sub (hP hx i)))

theorem smaller (hi : ¬Fixed P i) (hv : v i = 1) (hz : ∀ j, Fixed P j → v j = 0) :
    (missing (extend P i v)).card < (missing P).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_def]
  constructor
  · intro j hj
    rw [mem_missing] at hj ⊢
    exact fun he => hj fun x => by simp [extend_apply, hz j he, he x]
  · intro h
    have hn := mem_missing.mp (h (mem_missing.mpr hi))
    exact hn fun x => by simp [extend_apply, hv]

theorem irrational_entry (hq : Generic q) (he : P q = q) (hi : ¬Fixed P i) :
    ∃ j, ¬RatVal (P (unitV j) i) := by
  by_contra! h
  have hl : RatL ((coord i).comp P - coord i) := fun j =>
    (h j).sub ((unitV_zed j i).rat)
  have hh := hq hl (by simp [he])
  apply hi
  exact fun x => sub_eq_zero.mp (hh x)

theorem tiny_period (hP : StdMap P) (hq : Generic q) (he : P q = q) (hi : ¬Fixed P i) :
    ∃ m x : Space ι, HIntV m ∧ m - P x ≠ 0 ∧ TinyV (m - P x) ∧
      ∀ j, Fixed P j → (m - P x) j = 0 := by
  obtain ⟨j,hj⟩ := irrational_entry hq he hi
  obtain ⟨t,m,ht,hz,hm,ha⟩ := recurrence (P (unitV j))
  refine ⟨m,t • unitV j,hm,?_,by rw [map_smul]; exact ha,?_⟩
  · intro h0
    rw [map_smul,sub_eq_zero] at h0
    have hr : m i / t = P (unitV j) i := by
      rw [h0,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ ht.pos.ne']
    have hs : Std (m i / t) := by rw [hr]; exact hP (unitV_std _) i
    exact hj (hr ▸ (hm i).ratio_std hz hs)
  · intro k hk
    rw [map_smul, Pi.sub_apply, Pi.smul_apply, hk (unitV j)]
    have hb := ha k
    change Tiny (m k - t * P (unitV j) k) at hb
    rw [hk (unitV j)] at hb
    exact ((hm k).sub (hz.mul (unitV_zed j k).hint)).small
      (abs_lt.mpr ⟨Std.one.neg.near.lt hb (by norm_num), hb.lt Std.one.near zero_lt_one⟩)

end Kronecker
end CubicMin
