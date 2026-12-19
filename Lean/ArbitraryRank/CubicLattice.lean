import CubicTransfer

/-! The integer lattice in the ultrapower. Bounded coordinates on this
lattice are standard integers. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter Hyperreal ArchimedeanClass

def Zed (x : ℝ*) : Prop := ∃ k : ℤ, x = k
def RatVal (x : ℝ*) : Prop := ∃ k : ℚ, x = k
def HInt (x : ℝ*) : Prop := ∃ f, Track f x ∧ ∀ n, Zed (f n)

variable {x y : ℝ*} {f : ℕ → ℝ*}

theorem Zed.std (hx : Zed x) : Std x := by obtain ⟨k, rfl⟩ := hx; exact Std.int _
theorem Zed.hint (hx : Zed x) : HInt x := ⟨_, hx.std.track, fun _ => hx⟩
theorem Zed.rat (hx : Zed x) : RatVal x := by obtain ⟨k,rfl⟩ := hx; exact ⟨k, by simp⟩
theorem RatVal.std (hx : RatVal x) : Std x := by
  obtain ⟨k,rfl⟩ := hx
  rw [← map_ratCast (coeRingHom : ℝ →+*o ℝ*)]
  exact Std.real _
theorem Zed.zero : Zed 0 := ⟨0, by simp⟩
theorem Zed.one : Zed 1 := ⟨1, by simp⟩
theorem Zed.add (hx : Zed x) (hy : Zed y) : Zed (x+y) := by
  obtain ⟨k,rfl⟩ := hx; obtain ⟨l,rfl⟩ := hy; exact ⟨k+l, by simp⟩
theorem Zed.sub (hx : Zed x) (hy : Zed y) : Zed (x-y) := by
  obtain ⟨k,rfl⟩ := hx; obtain ⟨l,rfl⟩ := hy; exact ⟨k-l, by simp⟩
theorem Zed.neg (hx : Zed x) : Zed (-x) := by simpa using Zed.zero.sub hx
theorem Zed.mul (hx : Zed x) (hy : Zed y) : Zed (x*y) := by
  obtain ⟨k,rfl⟩ := hx; obtain ⟨l,rfl⟩ := hy; exact ⟨k*l, by simp⟩
theorem Zed.div (hx : Zed x) (hy : Zed y) : RatVal (x/y) := by
  obtain ⟨k,rfl⟩ := hx; obtain ⟨l,rfl⟩ := hy; exact ⟨(k : ℚ)/l, by simp⟩
theorem RatVal.sub (hx : RatVal x) (hy : RatVal y) : RatVal (x-y) := by
  obtain ⟨k,rfl⟩ := hx; obtain ⟨l,rfl⟩ := hy; exact ⟨k-l, by simp⟩
theorem RatVal.add (hx : RatVal x) (hy : RatVal y) : RatVal (x+y) := by
  obtain ⟨k,rfl⟩ := hx; obtain ⟨l,rfl⟩ := hy; exact ⟨k+l, by simp⟩
theorem RatVal.mul (hx : RatVal x) (hy : RatVal y) : RatVal (x*y) := by
  obtain ⟨k,rfl⟩ := hx; obtain ⟨l,rfl⟩ := hy; exact ⟨k*l, by simp⟩

theorem HInt.zero : HInt 0 := Zed.zero.hint
theorem HInt.one : HInt 1 := Zed.one.hint
theorem HInt.add (hx : HInt x) (hy : HInt y) : HInt (x+y) := by
  obtain ⟨f,hf,h⟩ := hx; obtain ⟨g,hg,h'⟩ := hy
  exact ⟨_, hf.add hg, fun n => (h n).add (h' n)⟩
theorem HInt.sub (hx : HInt x) (hy : HInt y) : HInt (x-y) := by
  obtain ⟨f,hf,h⟩ := hx; obtain ⟨g,hg,h'⟩ := hy
  exact ⟨_, hf.sub hg, fun n => (h n).sub (h' n)⟩
theorem HInt.neg (hx : HInt x) : HInt (-x) := by simpa using HInt.zero.sub hx
theorem HInt.mul (hx : HInt x) (hy : HInt y) : HInt (x*y) := by
  obtain ⟨f,hf,h⟩ := hx; obtain ⟨g,hg,h'⟩ := hy
  exact ⟨_, hf.mul hg, fun n => (h n).mul (h' n)⟩
theorem HInt.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ*}
    (h : ∀ i ∈ s, HInt (f i)) : HInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HInt.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j h' => h j (Finset.mem_insert_of_mem h'))

theorem HInt.gap (hx : HInt x) (h : 0 < x) : 1 ≤ x := by
  obtain ⟨f,hf,hz⟩ := hx
  apply (Std.one.track.le hf).mpr
  filter_upwards [hf.pos.mp h] with n hn
  obtain ⟨k,hk⟩ := hz n
  rw [hk] at hn ⊢
  exact_mod_cast Int.add_one_le_of_lt (Int.cast_pos.mp hn)

theorem HInt.small (hx : HInt x) (h : |x| < 1) : x = 0 := by
  rcases lt_trichotomy x 0 with ha|ha|ha
  · exact False.elim ((hx.neg.gap (neg_pos.mpr ha)).not_gt (by rwa [abs_of_neg ha] at h))
  · exact ha
  · exact False.elim ((hx.gap ha).not_gt (by rwa [abs_of_pos ha] at h))

theorem HInt.finite (hx : HInt x) (hl : Lim x) : Zed x := by
  let k := ⌊stdPart x⌋
  have hk : (k : ℝ*) ≤ sh x := by
    change (k : ℝ*) ≤ coeRingHom (stdPart x)
    rw [← map_intCast coeRingHom k]
    exact coe_le_coe.mpr (Int.floor_le _)
  have hk' : sh x < (k : ℝ*) + 1 := by
    change coeRingHom (stdPart x) < (k : ℝ*) + 1
    rw [← map_intCast coeRingHom k, ← map_one coeRingHom, ← map_add]
    exact coe_lt_coe.mpr (Int.lt_floor_add_one _)
  have hs := hl.near.sub (Std.int k).near
  have hlow : -1 < x - k := Std.one.neg.near.lt hs (by linarith)
  have hup : x - k < 1 := hs.lt Std.one.near (by linarith)
  exact ⟨k, sub_eq_zero.mp ((hx.sub (Zed.hint ⟨k,rfl⟩)).small (abs_lt.mpr ⟨hlow,hup⟩))⟩

theorem hint_floor (x : ℝ*) : ∃ y, HInt y ∧ Lim (x-y) := by
  obtain ⟨f,rfl⟩ := ofSeq_surjective x
  let k := fun n => ⌊f n⌋
  have ht : Track (fun n => (k n : ℝ*)) (ofSeq fun n => (k n : ℝ)) := by
    have hc (n) : ((k n : ℝ) : ℝ*) = k n := map_intCast coeRingHom _
    simpa only [hc] using Track.ofReal (fun n => (k n : ℝ))
  refine ⟨_, ⟨_, ht, fun n => ⟨k n,rfl⟩⟩, Lim.one.of_le ?_ ?_⟩
  · rw [sub_nonneg, ofSeq_le_ofSeq]
    exact Eventually.of_forall fun _ => Int.floor_le _
  · rw [sub_le_iff_le_add]
    change ofSeq f ≤ ofSeq (fun n => 1 + (k n : ℝ))
    exact ofSeq_le_ofSeq.mpr (Eventually.of_forall fun n => by
      rw [add_comm]; exact (Int.lt_floor_add_one _).le)

theorem HInt.ratio_std (hx : HInt x) (hy : HInt y) (h : Std (x/y)) : RatVal (x/y) := by
  obtain ⟨f,hf,h⟩ := hx
  obtain ⟨g,hg,h'⟩ := hy
  rename_i hs
  obtain ⟨n,hn⟩ := (((hf.div hg).eq hs.track).mp rfl).exists
  exact hn ▸ (h n).div (h' n)

variable {ι : Type} {a b : Space ι}
def HIntV (x : Space ι) : Prop := ∀ i, HInt (x i)
def ZedV (x : Space ι) : Prop := ∀ i, Zed (x i)
def RatV (x : Space ι) : Prop := ∀ i, RatVal (x i)

theorem ZedV.std (ha : ZedV a) : StdV a := fun i => (ha i).std
theorem ZedV.hint (ha : ZedV a) : HIntV a := fun i => (ha i).hint
theorem ZedV.rat (ha : ZedV a) : RatV a := fun i => (ha i).rat
theorem ZedV.zero : ZedV (0 : Space ι) := fun _ => Zed.zero
theorem HIntV.zero : HIntV (0 : Space ι) := fun _ => HInt.zero
theorem HIntV.add (ha : HIntV a) (hb : HIntV b) : HIntV (a + b) := fun i => (ha i).add (hb i)
theorem HIntV.sub (ha : HIntV a) (hb : HIntV b) : HIntV (a - b) := fun i => (ha i).sub (hb i)
theorem HIntV.neg (ha : HIntV a) : HIntV (-a) := fun i => (ha i).neg
theorem HIntV.smul (ha : HIntV a) (hx : HInt x) : HIntV (x • a) := fun i => hx.mul (ha i)
theorem HIntV.finite (ha : HIntV a) (hl : LimV a) : ZedV a := fun i => (ha i).finite (hl i)
theorem HIntV.track (ha : HIntV a) : ∃ u, TrackV u a ∧ ∀ n, ZedV (u n) := by
  choose f hf h using ha
  exact ⟨fun n i => f i n, hf, fun n i => h i n⟩
theorem RatV.std (ha : RatV a) : StdV a := fun i => (ha i).std

theorem unitV_zed [Fintype ι] (i : ι) : ZedV (unitV i) := by
  classical
  intro j
  simp only [unitV, Pi.basisFun_apply, Pi.single_apply]
  split
  · exact Zed.one
  · exact Zed.zero

end CubicMin
