import CubicReflectPair

/-! Exactly three slots over every conjugate primitive block.
The joint spanning theorem gives the equality hypothesis of the
finite reflection argument directly. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois.Fiber
open scoped Classical
open CubicSupports
variable {ι : Type} [Fintype ι] {F : Tensor ι} {P A S : M ι} {f : Marked ι}
  {u : Space ι}

variable (h : F.RealGrade P A) (he : Extension f F) (hu : f.Axis u)
include h he hu

theorem configuration [Nonempty (Fiber P A S)] :
    Configuration (family S h he hu) W (project h.toGrade) (F.cut S) := by
  have hf := he.faithful hu.faithful
  obtain ⟨i⟩ := ‹Nonempty (Fiber P A S)›
  have hs := atom i h.atom
  refine ⟨?_,?_,retract h.toGrade hf (h.invariant he hu h.real),
    fun x y z => (F.swap ..).trans (F.swap' ..),?_,?_,?_⟩
  · have hn := (grade i h.toGrade).nonzero hf hs.nonzero
    have hh : ∃ x, proj i x ≠ 0 := by
      by_contra! hx
      exact hn (LinearMap.ext hx)
    obtain ⟨x,hx⟩ := hh
    exact ⟨i,⟨_,(grade i h.toGrade).pa x⟩,fun hz => hx (congrArg Subtype.val hz),
      (grade i h.toGrade).aa x⟩
  · intro x hx;apply Subtype.ext
    exact (system h he hu hs).common (v := x.val) (fun j => (mem_W ..).mp (hx j))
  · intro j x y hx hy z
    have ht := (grade j h.toGrade).isotropic x.val y.val z.val
    rw [(mem_W ..).mp hx,(mem_W ..).mp hy] at ht
    exact ht
  · intro j x y z
    exact ((grade j h.toGrade).polar x.val y.val z.val).trans
      (by rw [on_piece];rfl)
  · intro j a ha x hx
    exact transport h he hu ha hx

theorem distinct (S : M ι) : Function.Injective (fun i : Fiber P A S => W i) := by
  intro i j hij
  change W i = W j at hij
  have hi := grade i h.toGrade
  have hj := grade j h.toGrade
  have hs := atom i h.atom
  apply ext
  apply (system h he hu hs).unique i j hi.ap hj.ap hs.idem
  · intro v
    have hw : (⟨_,hj.pa v⟩ : piece S) ∈ W j := hj.aa v
    rw [← hij] at hw
    exact hw
  intro v
  have hw : (⟨_,hi.pa v⟩ : piece S) ∈ W i := hi.aa v
  rw [hij] at hw
  exact hw

theorem full_span (hs : F.Atom S) :
    Submodule.span K (large (fun i : Fiber P A S => W i)) = ⊤ := by
  let J := fun i : Fiber P A S => proj i
  let T := Submodule.span K (large (fun i : Fiber P A S => W i))
  have hle : Submodule.span K {v | Joint S J v} ≤ T.comap hs.extract := by
    apply Submodule.span_le.mpr
    intro x hx
    change Joint S J x at hx
    change hs.extract x ∈ T
    apply Submodule.subset_span
    constructor
    · intro hz
      exact hx.2.1 (hx.1.symm.trans (congrArg Subtype.val hz))
    have heq : supp (fun i : Fiber P A S => W i) (hs.extract x) =
        (↑(support J x) : Set (Fiber P A S)) := by
      ext i
      change hs.extract x ∈ W i ↔ i ∈ support J x
      rw [mem_W,hs.value,hx.1,in_support]
    rw [heq,Set.ncard_coe_finset,Nat.card_eq_fintype_card]
    have he' := hx.2.2.1
    unfold charge at he'
    omega
  apply top_le_iff.mp
  intro x _
  have hm : hs.extract x.val ∈ T := hle ((system h he hu hs).span (on_piece x))
  rwa [hs.fixed] at hm

theorem three [Nonempty (Fiber P A S)] : Nat.card (Fiber P A S) = 3 := by
  obtain ⟨i⟩ := ‹Nonempty (Fiber P A S)›
  have hs := atom i h.atom
  exact (configuration (S := S) h he hu).three_card (full_span h he hu hs)
    (fun x y z => F.swap ..) hs.indecomposable (hs.rad (he.faithful hu.faithful))
    (distinct h he hu S)

theorem orthogonal {i j : Fiber P A S} (hne : i ≠ j) (v) :
    proj i (proj j v) = 0 := by
  have : Nonempty (Fiber P A S) := ⟨i⟩
  have hj := grade j h.toGrade
  let x : piece S := ⟨_,hj.pa v⟩
  have hh := (configuration (S := S) h he hu).orthogonal (three h he hu) hne
    (show x ∈ W j from hj.aa v)
  exact congrArg Subtype.val hh

theorem sum [Nonempty (Fiber P A S)] (v) : (∑ i : Fiber P A S, proj i v) = S v := by
  obtain ⟨i⟩ := ‹Nonempty (Fiber P A S)›
  have hs := atom i h.atom
  have hx := system h he hu hs
  have hr := hx.action (hs.idem v)
  have hn : Fintype.card (Fiber P A S) = 3 := Nat.card_eq_fintype_card.symm.trans (three h he hu)
  have hh (j : Fiber P A S) : proj j (S v) = proj j v := (grade j h.toGrade).ap v
  rw [hx.vanishes (hs.idem v),eq_comm,sub_eq_zero,hn] at hr
  simp only [hh,Nat.cast_ofNat] at hr
  exact smul_right_injective (V ι) (show (3 : K) ≠ 0 by norm_num) hr

#print axioms three
#print axioms sum
end CubicMin.Galois.Fiber
