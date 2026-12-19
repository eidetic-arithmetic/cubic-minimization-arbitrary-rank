import CubicFrameTest
import CubicAxis
import CubicSplitField

/-! The two directions of the frame sieve on the actual input.
Lattice points pass using only the integer frame theorem. A real
candidate passing the sieve has a short basis in every free chart. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {ι : Type} {n k : ℕ} {x : Space (Fin n)} {u : ℕ → Space (Fin n)}
  {p : Input n} {z : ℤ}

theorem ZedV.aff {y : Space ι} (hy : ZedV y) : ZedV (CubicMin.aff y) := by
  rintro (_|i)
  · exact Zed.one
  · exact hy i

theorem Free.aff [Fintype ι] {y : Space ι} (hy : Free y) : Generic (CubicMin.aff y) := by
  intro l hl he v
  have h0 : Lim (l (CubicMin.aff (0 : Space ι))) :=
    (hl.std (StdV.zero.aff)).lim
  have hr : RatL (l.comp hor) := fun i => hl.eval (unitV_zed i).rat.hor
  have ha : l (CubicMin.aff 0) + l (hor y) = 0 := by
    simpa only [aff_none,spatial_aff,one_smul,map_add] using
      (congrArg l (pack_split (CubicMin.aff y))).symm.trans he
  have hh (w) : l (hor w) = 0 :=
    hy hr (by rw [LinearMap.comp_apply,eq_neg_of_add_eq_zero_right ha];exact h0.neg) w
  rw [hh,add_zero] at ha
  rw [pack_split v,map_add,map_smul,ha,hh,smul_zero,add_zero]

theorem ShortAt.nondegenerate [Fintype ι] {y : Space ι} (h : ShortAt y) {l : Form ι}
    (hl : AlgL l) {T : ℝ*} (hT : Huge T) (hy : LimV (T⁻¹ • y)) (he : l y = 0) : l = 0 := by
  obtain ⟨e,-,-,hh⟩ := h hT hy Unit (fun _ => l) (fun _ => hl)
  have hz (j : ι) : l (e (unitV j)) = 0 := by
    obtain ⟨s,-,hs⟩ := hh () j
    rwa [he,zero_mul] at hs
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  rw [← unitV_sum w,map_sum,map_sum]
  simp [hz]

abbrev FrameAtlas := ∀ k : ℕ, FrameBook (Index k)

namespace FrameAtlas
variable {D : FrameAtlas}

def Lattice (D : FrameAtlas) : Prop := ∀ k, (D k).Lattice (fun x => x none = 1)

def Test (D : FrameAtlas) (b : ℕ) (x : Space (Fin n)) : Prop :=
  ∀ ⦃k⦄ (s : Slice n k), s.Tested b → ∀ ⦃y⦄, StdV y → s.atPoint y = x →
    (D k).Pass b (aff y)

theorem Lattice.test (h : D.Lattice) (hx : ZedV x) (b : ℕ) : D.Test b x := by
  intro k s _ y _ he
  have hy := (s.zed_iff y).mp (he.symm ▸ hx)
  exact (h k).pass rfl hy.aff b

theorem limit (hu : TrackV u x) (h : ∀ᶠ b in along, D.Test b (u b))
    (s : Slice n k) {y} (he : s.atPoint y = x) (hy : Free y) : ShortAt (aff y) := by
  obtain ⟨v,hv⟩ := trackV y
  apply FrameBook.short (D := D k) hy.aff hv.aff
  filter_upwards [h,s.tested,((s.onTrack hv).eq hu).mp he] with b hb hs he'
  exact hb s hs (hv.std b) he'

theorem passes (h : D.Lattice) (hb : p.bounded) (hz : p.reaches z) :
    ∃ x, ZedV x ∧ ∀ b, p.Stage z b x ∧ D.Test b x := by
  obtain ⟨x,hx,hc⟩ := (Input.candidate_iff hb).mp hz
  exact ⟨x,hx,fun b => ⟨hc.stage b,h.test hx b⟩⟩

theorem separates (hb : p.bounded) (hn : ¬p.reaches z)
    (hs : ∀ b, ∃ x, StdV x ∧ p.Stage z b x ∧ D.Test b x) :
    ∃ k, ∃ s : Slice n k, ∃ y d w t, (s.model p).Chart y ∧
      (s.model p).EndFlag y d w ∧ t.Alg ∧
      Large (s.model p).marked (s.model p).rays (hor (y-w)) t := by
  choose u hu hu' using hs
  obtain ⟨x,hx⟩ := of_std_trackV hu
  have h := Input.stage_limit hx (Eventually.of_forall fun b => (hu' b).1)
  obtain ⟨k,s,y,d,w,t,-,hy,hf,ht⟩ := h.separate hb hn
    (fun _ s _ he hh => limit (D := D) hx (Eventually.of_forall fun b => (hu' b).2) s he hh)
  obtain ⟨t',ha,ht'⟩ := ht.algebraic hy.rational.marked hy.regular.faithful (hy.directions hf).alg
  exact ⟨k,s,y,d,w,t',hy,hf,ha,ht'⟩

end FrameAtlas
#print axioms FrameAtlas.passes
#print axioms FrameAtlas.separates
end CubicMin
