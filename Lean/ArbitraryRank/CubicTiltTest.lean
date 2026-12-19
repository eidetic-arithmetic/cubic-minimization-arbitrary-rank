import CubicTilt
import CubicOrbitSpan

/-! Transfer of the second frame sieve. The exceptional list is tested
on the original chart point. The normalized point may be nongeneric. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {ι : Type} {g h : Op ι} {P : Space ι → Prop} {f : Marked ι}
  {s : Finset (Op ι)} {x y : Space ι} {v w : ℕ → Space ι}

theorem Tilt.id : Tilt f P LinearMap.id :=
  ⟨StdMap.id,fun _ _ _ => rfl,fun _ _ => ⟨1,Std.one,one_ne_zero,(one_smul _ _).symm⟩⟩

theorem Tilt.comp (hg : Tilt f P g) (hh : Tilt f P h) : Tilt f P (g.comp h) := by
  refine ⟨hg.std.comp hh.std,fun _ _ _ => (hg.preserves ..).trans (hh.preserves ..),?_⟩
  intro v hv
  obtain ⟨a,ha,ha',he⟩ := hg.scalar hv
  obtain ⟨b,hb,hb',he'⟩ := hh.scalar hv
  exact ⟨b*a,hb.mul ha,mul_ne_zero hb' ha',by rw [LinearMap.comp_apply,he',map_smul,he,smul_smul]⟩

theorem Tilt.word (hs : ∀ g ∈ s, Tilt f P g) {r} (hg : g ∈ words s r) : Tilt f P g :=
  words_induction (p := Tilt f P) hg Tilt.id fun a ha _ hb => (hs a ha).comp hb

theorem fixed_witness {α : Type*} {J : Finset α} {p : ℕ → α → Prop}
    (h : ∀ᶠ b in along, ∃ a ∈ J, p b a) : ∃ a ∈ J, ∀ᶠ b in along, p b a := by
  classical
  by_contra! hn
  have hz : ∀ᶠ b in along, ∀ a ∈ J, ¬p b a :=
    J.eventually_all.mpr hn
  obtain ⟨b,⟨a,ha,hb⟩,he⟩ := (h.and hz).exists
  exact he a ha hb

variable [Fintype ι]

namespace FrameBook
variable {D : FrameBook ι} {b : ℕ}

def Retest (D : FrameBook ι) (s : Finset (Op ι)) (b : ℕ) (x y : Space ι) : Prop :=
  ∀ r ≤ b, D.Clear r x →
    ∃ a ∈ words s (Fintype.card ι ^ (D.avoid r).card), D.Trial r b (a y)

theorem Lattice.retest {domain} (h : D.Lattice domain) (hg : Generated s g) (hx : g y = x)
    (hy : ∀ a, Generated s a → domain (a y) ∧ ZedV (a y)) (b : ℕ) : D.Retest s b x y := by
  intro r hle hc
  have he : ∀ l : ↥(D.avoid r), l.val (g y) ≠ 0 := fun l => by rw [hx];exact hc _ l.property
  obtain ⟨A,hA,hA'⟩ := OrbitSpan.avoid (fun l : ↥(D.avoid r) => l.val) hg he
  obtain ⟨hd,hz⟩ := hy A ⟨_,hA⟩
  rw [Fintype.card_coe] at hA
  exact ⟨A,hA,h.pass hd hz b r hle (fun l hl => hA' ⟨l,hl⟩)⟩

theorem trials (hg : Generic x) (hv : TrackV v x) (hw : TrackV w y)
    (hs : ∀ a ∈ s, Tilt f P a) (hr : ∀ᶠ b in along, D.Retest s b (v b) (w b)) :
    D.Trials (Tilted f P y) := by
  intro r
  have hh := (hr.and ((eventually_nat r).and (D.clear hg hv r))).mono
    (fun _ he => he.1 r he.2.1 he.2.2)
  obtain ⟨a,ha,he⟩ := fixed_witness (p := fun b (a : Op ι) => D.Trial r b (a (w b))) hh
  have ht := Tilt.word hs ha
  exact ⟨a y,_,⟨a,ht,rfl⟩,ht.std.onTrack hw,he⟩

end FrameBook
#print axioms FrameBook.Lattice.retest
#print axioms FrameBook.trials
end CubicMin
