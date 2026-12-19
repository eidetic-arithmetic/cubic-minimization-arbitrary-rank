import CubicCoordinates
import CubicRealLevels

/-! Testing all bounded rows already tests each primitive row. Thus the image-lattice check can use just scalar integrality. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

open RCF.Level

variable {k b : ℕ} {y : Space (Fin k)}

theorem rows_iff :
    (∀ a : Space (Fin k), ZedV a → Box b a →
      |∑ i, a i * y i| ≤ (b : ℝ*) → Zed (∑ i, a i * y i)) ↔ Levels b y := by
  constructor
  · intro h l hl hc hy
    obtain ⟨f,rfl⟩ := represents hl hc
    let a := fun i => (f i).val
    let d := Finset.univ.gcd a
    choose c he using fun i => show d ∣ a i from Finset.gcd_dvd (Finset.mem_univ i)
    have hs (x : Space (Fin k)) : row a x = (d:ℝ*) * row c x := by
      rw [eval,eval,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [he i,Int.cast_mul,mul_assoc]
    change |row a y| ≤ (b:ℝ*) at hy
    change ∃ v, ZedV v ∧ row a v = row a y
    by_cases hd : (d:ℝ*) = 0
    · exact ⟨0,ZedV.zero,by rw [hs,hs,hd,zero_mul,zero_mul]⟩
    have h1 : 1 ≤ |(d:ℝ*)| := le_of_not_gt fun ht =>
      hd ((show Zed (d:ℝ*) from ⟨_,rfl⟩).hint.small ht)
    have shrink (v : ℝ*) : |v| ≤ |(d:ℝ*) * v| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) h1
    have hbox : Box b (zvec c) := by
      intro i
      apply (shrink _).trans
      have hi := RCF.small_bound (f i)
      change |(a i : ℝ*)| ≤ (b:ℝ*) at hi
      rw [he i,Int.cast_mul] at hi
      exact hi
    have hz : Zed (row c y) := by
      rw [hs] at hy
      have h' := (shrink _).trans hy
      rw [eval] at h' ⊢
      exact h _ (zvec_zed c) hbox h'
    obtain ⟨m,hm⟩ := hz
    rw [hs y,hm,← Int.cast_mul,image]
    exact dvd_mul_right d m
  intro h a ha hb hh
  obtain ⟨c,rfl⟩ := ha.exact
  have hh' : |row c y| ≤ (b:ℝ*) := by rw [eval];exact hh
  obtain ⟨v,hv,he⟩ := h (int c) (fun j => by rw [coeff];exact hb j) hh'
  have hh := (int c).eval hv
  rw [he,eval] at hh
  exact hh

variable {m n : A → ℕ} {hn : Knows A n} {x : (p : A) → Space (Fin (n p))}

theorem Vector.levels (h : Vector D (Shape.fin hn) x) (hb : Knows A m) :
    Says D A (fun p => Levels (m p) (x p)) := by
  refine (Says.allZ (Shape.fin hn) hb (P := fun p a =>
    |∑ i, a i * x p i| ≤ (m p : ℝ*) → Zed (∑ i, a i * x p i)) ?_).congr
      fun _ => rows_iff
  intro B j a ha _ _
  have hv : Expr D B (fun p => ∑ i, a p i * x (j p) i) :=
    ((Shape.fin hn).atP j).sum fun l i hi => (ha l i hi).mul ((h.pull j) l i hi)
  exact ((hv.abs.le (Expr.nat (j.known hb))).imp (hv.zbox (j.known hb))).congr
    fun _ => ⟨fun e q => (e q).1,fun e q => ⟨e q,q⟩⟩

#print axioms rows_iff
#print axioms Vector.levels
end CubicMin.Machine
