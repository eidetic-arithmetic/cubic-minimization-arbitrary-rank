import CubicScale

/-! Coordinate transfer for the finite algebraic tests used below. A track
is a sequence of standard objects representing a specified element. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter Hyperreal ArchimedeanClass

abbrev along := (hyperfilter ℕ : Filter ℕ)

structure Track (f : ℕ → ℝ*) (x : ℝ*) : Prop where
  real : ∀ n, Std (f n)
  val : ofSeq (fun n => stdPart (f n)) = x

variable {x y : ℝ*} {f g : ℕ → ℝ*}

theorem Track.ofReal (u : ℕ → ℝ) :
    Track (fun n => (u n : ℝ*)) (ofSeq u) :=
  ⟨fun n => Std.real _, by simp only [stdPart_coe]⟩

theorem track (x : ℝ*) : ∃ f, Track f x := by
  obtain ⟨f, rfl⟩ := ofSeq_surjective x
  exact ⟨_, Track.ofReal f⟩

theorem Std.track (hx : Std x) : Track (fun _ => x) x := ⟨fun _ => hx, hx⟩

theorem Track.eq (hf : Track f x) (hg : Track g y) :
    x = y ↔ ∀ᶠ n in along, f n = g n := by
  rw [← hf.val, ← hg.val]
  refine (Germ.coe_eq (l := along)).trans ?_
  apply eventually_congr
  filter_upwards with n
  rw [← coe_eq_coe, show (↑(stdPart (f n)) : ℝ*) = f n from hf.real n,
    show (↑(stdPart (g n)) : ℝ*) = g n from hg.real n]

theorem Track.le (hf : Track f x) (hg : Track g y) :
    x ≤ y ↔ ∀ᶠ n in along, f n ≤ g n := by
  rw [← hf.val, ← hg.val, ofSeq_le_ofSeq]
  apply eventually_congr
  filter_upwards with n
  rw [← coe_le_coe, show (↑(stdPart (f n)) : ℝ*) = f n from hf.real n,
    show (↑(stdPart (g n)) : ℝ*) = g n from hg.real n]

theorem Track.lt (hf : Track f x) (hg : Track g y) :
    x < y ↔ ∀ᶠ n in along, f n < g n := by
  rw [← hf.val, ← hg.val, ofSeq_lt_ofSeq]
  apply eventually_congr
  filter_upwards with n
  rw [← coe_lt_coe, show (↑(stdPart (f n)) : ℝ*) = f n from hf.real n,
    show (↑(stdPart (g n)) : ℝ*) = g n from hg.real n]

theorem Track.zero (hf : Track f x) : x = 0 ↔ ∀ᶠ n in along, f n = 0 := hf.eq Std.zero.track
theorem Track.nonneg (hf : Track f x) : 0 ≤ x ↔ ∀ᶠ n in along, 0 ≤ f n := Std.zero.track.le hf
theorem Track.pos (hf : Track f x) : 0 < x ↔ ∀ᶠ n in along, 0 < f n := Std.zero.track.lt hf

theorem Track.add (hf : Track f x) (hg : Track g y) :
    Track (fun n => f n + g n) (x + y) := by
  refine ⟨fun n => (hf.real n).add (hg.real n), ?_⟩
  rw [← hf.val, ← hg.val]
  simp only [stdPart_add (hf.real _).lim (hg.real _).lim]
  rfl
theorem Track.neg (hf : Track f x) : Track (fun n => -f n) (-x) := by
  refine ⟨fun n => (hf.real n).neg, ?_⟩
  rw [← hf.val]
  simp only [stdPart_neg]
  rfl
theorem Track.sub (hf : Track f x) (hg : Track g y) :
    Track (fun n => f n - g n) (x - y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
theorem Track.mul (hf : Track f x) (hg : Track g y) :
    Track (fun n => f n * g n) (x * y) := by
  refine ⟨fun n => (hf.real n).mul (hg.real n), ?_⟩
  rw [← hf.val, ← hg.val]
  simp only [stdPart_mul (hf.real _).lim (hg.real _).lim]
  rfl
theorem Track.inv (hf : Track f x) : Track (fun n => (f n)⁻¹) (x⁻¹) := by
  refine ⟨fun n => (hf.real n).inv, ?_⟩
  rw [← hf.val]
  simp only [stdPart_inv]
  rfl
theorem Track.div (hf : Track f x) (hg : Track g y) :
    Track (fun n => f n / g n) (x / y) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem Track.sum {ι : Type*} {s : Finset ι} {u : ℕ → ι → ℝ*} {v : ι → ℝ*}
    (hu : ∀ i ∈ s, Track (fun n => u n i) (v i)) :
    Track (fun n => ∑ i ∈ s, u n i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Std.zero.track
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu _ (Finset.mem_insert_self ..)).add (ih fun j h => hu j (Finset.mem_insert_of_mem h))

variable {ι : Type} {u v w : ℕ → Space ι} {a b c : Space ι}

def TrackV (u : ℕ → Space ι) (a : Space ι) : Prop :=
  ∀ i, Track (fun n => u n i) (a i)
theorem trackV (a : Space ι) : ∃ u, TrackV u a := by
  choose f h using fun i => track (a i)
  exact ⟨fun n i => f i n, h⟩
theorem TrackV.std (hu : TrackV u a) (n : ℕ) : StdV (u n) := fun i => (hu i).real n
theorem StdV.track (ha : StdV a) : TrackV (fun _ => a) a := fun i => (ha i).track
theorem TrackV.add (hu : TrackV u a) (hv : TrackV v b) :
    TrackV (fun n => u n + v n) (a + b) := fun i => (hu i).add (hv i)
theorem TrackV.sub (hu : TrackV u a) (hv : TrackV v b) :
    TrackV (fun n => u n - v n) (a - b) := fun i => (hu i).sub (hv i)
theorem TrackV.smul (hu : TrackV u a) (hf : Track f x) :
    TrackV (fun n => f n • u n) (x • a) := fun i => hf.mul (hu i)

variable [Fintype ι]

theorem TrackV.eval {F : ℕ → Form ι} {l : Form ι} (hu : TrackV u a)
    (hF : ∀ ⦃z⦄, StdV z → Track (fun n => F n z) (l z)) :
    Track (fun n => F n (u n)) (l a) := by
  simp only [Form.expand (F _) (u _), Form.expand l a]
  exact Track.sum (u := fun n i => u n i * F n (unitV i))
    fun i _ => (hu i).mul (hF (unitV_std i))

theorem StdL.onTrack {l : Form ι} (hl : StdL l) (hu : TrackV u a) :
    Track (fun n => l (u n)) (l a) :=
  hu.eval (F := fun _ => l) fun _ hz => (hl hz).track
theorem StdB.onTrack {l : Bilin ι} (hl : StdB l) (hu : TrackV u a) (hv : TrackV v b) :
    Track (fun n => l (u n) (v n)) (l a b) := by
  apply hv.eval (F := fun n => l (u n))
  intro z hz
  exact StdL.onTrack (l := l.flip z) (fun _ hx => hl hx hz) hu
theorem StdT.onTrack {l : Trilin ι} (hl : StdT l) (hu : TrackV u a) (hv : TrackV v b)
    (hw : TrackV w c) : Track (fun n => l (u n) (v n) (w n)) (l a b c) := by
  apply hw.eval (F := fun n => l (u n) (v n))
  intro z hz
  apply hv.eval (F := fun n => (l (u n)).flip z) (l := (l a).flip z)
  intro y hy
  exact StdL.onTrack (l := (l.flip y).flip z) (fun _ hx => hl hx hy hz) hu

end CubicMin
