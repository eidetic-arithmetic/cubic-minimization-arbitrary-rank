import CubicPowerLift
import CubicStage

/-! Approximate a standard real matrix by rational boxes. All tests
later made on the boxes involve only real algebraic constants. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.PowerSystem
open Filter Hyperreal ArchimedeanClass
variable {ι : Type} [Fintype ι] {M : Op ι} {x : ℝ*}

def margin (b : ℕ) : ℝ* := ((b:ℝ*)+1)⁻¹

theorem margin_pos (b) : 0 < margin b := by unfold margin;positivity

theorem margin_rat (b) : RatVal (margin b) := by
  refine ⟨((b:ℚ)+1)⁻¹,?_⟩
  simp [margin]

theorem margin_track : Track margin (ω+1)⁻¹ := (track_nat.add Std.one.track).inv

theorem rational_close (hx : Std x) (b) :
    ∃ q : ℝ*, RatVal q ∧ |x-q| ≤ margin b := by
  let m := margin b
  have hm : Std m := (margin_rat _).std
  have h : stdPart x < stdPart (x+m) := by
    rw [← coe_lt_coe,show ↑(stdPart x) = x from hx,
      show ↑(stdPart (x+m)) = x+m from hx.add hm]
    exact lt_add_of_pos_right _ (margin_pos _)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  have hl := coe_lt_coe.mpr hq
  have hu := coe_lt_coe.mpr hq'
  have he : ((q : ℝ) : ℝ*) = q := map_ratCast coeRingHom q
  rw [he,show ↑(stdPart x) = x from hx] at hl
  rw [he,show ↑(stdPart (x+m)) = x+m from hx.add hm] at hu
  exact ⟨q,⟨q,rfl⟩,by rw [abs_of_neg (sub_neg.mpr hl)];change _ ≤ m;linarith⟩

structure Bracket (M : Op ι) where
  approx : ℕ → Entries ι ι
  rat : ∀ b, RatV (approx b)
  close : ∀ b i, |mat M i - approx b i| ≤ margin b

def bracket (h : StdMap M) : Bracket M := by
  choose p hr he using fun b i => rational_close (h.mat i) b
  exact ⟨p,hr,he⟩

def Bracket.In (B : Bracket M) (b : ℕ) (A : Entries ι ι) : Prop :=
  ∀ i, |A i - B.approx b i| ≤ margin b

theorem Bracket.limit (B : Bracket M) {X : ℕ → Entries ι ι} {A : Entries ι ι}
    (ht : TrackV X A) (hi : ∀ b, B.In b (X b)) (hm : StdMap M) : NearV A (mat M) := by
  intro i
  have h₁ : |A i - mat M i| ≤ (ω+1)⁻¹ + (ω+1)⁻¹ := by
    apply (((ht i).sub (hm.mat i).track).abs.le (margin_track.add margin_track)).mpr
    refine Eventually.of_forall fun b => ?_
    refine (abs_sub_le (X b i) (B.approx b i) (mat M i)).trans
      (add_le_add (hi b i) ?_)
    rw [abs_sub_comm]
    exact B.close _ _
  have he := (huge_omega.add Lim.one).inv
  have h₂ := Near.of_abs_le (show Tiny ((ω+1)⁻¹ + (ω+1)⁻¹) by simpa using he.add he) h₁
  simpa using h₂.add (hm.mat i).near

#print axioms Bracket.limit
end CubicMin.PowerSystem
