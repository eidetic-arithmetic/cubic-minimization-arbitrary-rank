import CubicRealIndex
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Representatives of every sign condition are obtained at roots,
at roots of the derivative, and on the two unbounded intervals. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Polynomial Filter Set
variable {x : ℝ} {p q : ℝ[X]} {s : Set ℝ}

theorem constant_sign (hc : IsPreconnected s) (h : ∀ t ∈ s, t ∉ zeros p)
    {x y} (hx : x ∈ s) (hy : y ∈ s) : sg (p.eval x) = sg (p.eval y) := by
  by_cases hp : p = 0
  · simp [hp]
  exact congrArg SignType.cast (hc.sign_eq_of_continuousOn p.continuousOn
    (fun t ht => mt (mem_zeros hp).mpr (h t ht)) hx hy)

def Between (p : ℝ[X]) (P : ℝ → Prop) : Prop :=
  ∀ s : Set ℝ, IsPreconnected s → (∀ t ∈ s, t ∉ zeros p) →
    ∀ x ∈ s, ∀ y ∈ s, P x → P y

def AtRoot (p : ℝ[X]) (P : ℝ → Prop) := ∃ t ∈ zeros p, P t

theorem rolle {a b : ℝ} (ha : a ∈ zeros p) (hb : b ∈ zeros p) (hlt : a < b) :
    ∃ c ∈ Ioo a b, c ∈ zeros (derivative p) := by
  have hp := ne_zero_of_mem_roots (Multiset.mem_toFinset.mp ha)
  have hd : derivative p ≠ 0 := by
    intro h
    rw [eq_C_of_derivative_eq_zero h] at ha
    simp [zeros] at ha
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_zero hlt p.continuousOn
    (((mem_zeros hp).mp ha).trans ((mem_zeros hp).mp hb).symm)
  rw [Polynomial.deriv] at he
  exact ⟨t,ht,(mem_zeros hd).mpr he⟩

theorem sample {P : ℝ → Prop} {b t : Prop} (h : Between p P)
    (hb : ∀ᶠ y in atBot, P y ↔ b) (ht : ∀ᶠ y in atTop, P y ↔ t) :
    (∃ x, P x) ↔ AtRoot p P ∨ AtRoot (derivative p) P ∨ b ∨ t := by
  constructor
  · rintro ⟨x,hx⟩
    by_cases hr : x ∈ zeros p
    · exact Or.inl ⟨x,hr,hx⟩
    right
    let l := (zeros p).filter (· < x)
    let r := (zeros p).filter (x < ·)
    by_cases hl : l.Nonempty
    · by_cases hu : r.Nonempty
      · let a := l.max' hl
        let b' := r.min' hu
        obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp (l.max'_mem hl)
        obtain ⟨hb',hb''⟩ := Finset.mem_filter.mp (r.min'_mem hu)
        obtain ⟨c,hc,hc'⟩ := rolle ha hb' (ha'.trans hb'')
        refine Or.inl ⟨c,hc',h (Ioo a b') isPreconnected_Ioo ?_ x ⟨ha',hb''⟩ c hc hx⟩
        intro z hz hz'
        rcases lt_trichotomy z x with he|he|he
        · exact hz.1.not_ge (l.le_max' _ (Finset.mem_filter.mpr ⟨hz',he⟩))
        · exact hr (he ▸ hz')
        · exact hz.2.not_ge (r.min'_le _ (Finset.mem_filter.mpr ⟨hz',he⟩))
      · obtain ⟨z,hz,he⟩ := ((eventually_gt_atTop x).and ht).exists
        refine Or.inr (Or.inr (he.mp (h (Ici x) isPreconnected_Ici ?_
          x (by simp) z hz.le hx)))
        intro a ha ha'
        exact hu ⟨a,Finset.mem_filter.mpr ⟨ha',lt_of_le_of_ne ha (fun e => hr (e ▸ ha'))⟩⟩
    · obtain ⟨z,hz,he⟩ := ((eventually_lt_atBot x).and hb).exists
      refine Or.inr (Or.inl (he.mp (h (Iic x) isPreconnected_Iic ?_
        x (by simp) z hz.le hx)))
      intro a ha ha'
      exact hl ⟨a,Finset.mem_filter.mpr ⟨ha',lt_of_le_of_ne ha (fun e => hr (e ▸ ha'))⟩⟩
  · rintro (⟨x,_,hx⟩ | ⟨x,_,hx⟩ | h' | h')
    · exact ⟨x,hx⟩
    · exact ⟨x,hx⟩
    · exact (hb.mono fun _ he => he.mpr h').exists
    · exact (ht.mono fun _ he => he.mpr h').exists

#print axioms sample
end CubicMin.RealQE
