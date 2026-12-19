import CubicQAtRoots
import CubicRealLine

/-! Eliminate one variable from a conjunction by a root sample, a derivative sample, and the two ends of the real line. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Polynomial Filter
open RealQE (skipZero skipZero_ne skipZero_eq Between zeros mem_zeros sg constant_sign accepts
  accepts_sign posEnd negEnd sample onBot onTop)
variable {A B C : Zone}

def cut (u : ℕ → ℝ[X]) (n : ℕ) := ∏ i ∈ Finset.range n, skipZero (u i)

theorem between (b : ℕ → Bool) (u : ℕ → ℝ[X]) (n : ℕ) :
    Between (cut u n) (meet b u n) := by
  have hc : cut u n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => skipZero_ne _
  intro s hs h x hx y hy hp i hi
  have he : ∀ t ∈ s, t ∉ zeros (u i) := by
    intro t ht hz
    have hu := ne_zero_of_mem_roots (Multiset.mem_toFinset.mp hz)
    have hd : u i ∣ cut u n := by
      have ha := Finset.dvd_prod_of_mem (fun i => skipZero (u i)) (Finset.mem_range.mpr hi)
      rwa [skipZero_eq hu] at ha
    obtain ⟨r,hr⟩ := hd
    apply h _ ht
    rw [mem_zeros hc,hr,eval_mul,(mem_zeros hu).mp hz,zero_mul]
  rw [← accepts_sign,← constant_sign hs he hx hy,accepts_sign]
  exact hp _ hi

def ends (e : ℝ[X] → ℝ) (b : ℕ → Bool) (u : ℕ → ℝ[X]) (n : ℕ) :=
  ∀ i < n, accepts (b i) (e (u i))

theorem tails {e : ℝ[X] → ℝ} {l : Filter ℝ}
    (he : ∀ f : ℝ[X], ∀ᶠ x in l, sg (f.eval x) = e f)
    (b : ℕ → Bool) (u : ℕ → ℝ[X]) (n : ℕ) :
    ∀ᶠ x in l, meet b u n x ↔ ends e b u n := by
  have ha : ∀ᶠ x in l, ∀ i ∈ Finset.range n, sg ((u i).eval x) = e (u i) :=
    (Finset.range n).eventually_all.mpr fun _ _ => he _
  filter_upwards [ha] with x hx
  unfold meet ends
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [← hx i (Finset.mem_range.mpr hi),accepts_sign]

theorem Expr.accept {f : A → ℝ} {v : A → Bool} (h : Expr A f) (hv : Seen A v) :
    Says A (fun p => accepts (v p) (f p)) := by
  have hc := Says.known hv
  exact ((hc.and h.pos).or (hc.no.and (h.eq Expr.zero))).congr fun p => by
    cases v p <;> simp [accepts]

namespace Family
variable {b : A → ℕ → Bool} {u : A → ℕ → ℝ[X]} {n : A → ℕ}

theorem product (h : Family A b u n) : Series A (fun p => cut (u p) (n p)) := by
  refine Series.iterate (r := fun p i => cut (u p) i) h.length
    (Series.one.congr fun _ => by simp [cut]) ?_
  intro B j i hi he hs
  have t := h.poly j i hi he
  refine (hs.mul (t.add (Series.const (t.lead.eq Expr.zero)))).congr fun p => ?_
  rw [cut,cut,Finset.prod_range_succ,skipZero]

theorem line (h : Family A b u n) : Says A (fun p => ∃ x, meet (b p) (u p) (n p) x) := by
  have bot : Says A (fun p => ends negEnd (b p) (u p) (n p)) :=
    Says.each (P := fun p i => accepts (b p i) (negEnd (u p i))) h.length
      fun j i hi he => (h.poly j i hi he).back.accept (h.sign j i hi he)
  have top : Says A (fun p => ends posEnd (b p) (u p) (n p)) :=
    Says.each (P := fun p i => accepts (b p i) (posEnd (u p i))) h.length
      fun j i hi he => (h.poly j i hi he).front.accept (h.sign j i hi he)
  exact ((h.test h.product).or ((h.test h.product.deriv).or (bot.or top))).congr
    fun p => (sample (between (b p) (u p) (n p)) (tails onBot _ _ _) (tails onTop _ _ _)).symm

end Family

#print axioms between
#print axioms Family.line
end CubicMin.Machine.QE
