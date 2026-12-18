import CubicArithmeticBeyondMinimization.Part3_AdjacentMinima.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Adjacent
noncomputable section
variable (E : ℕ → ℕ → ℝ → Prop) (C c : ℝ)

/-- Feasible energies of an entire nested slice. E describes one block
including the leading cubic, excluding the interaction with the next scale. -/
inductive Chain : List ℕ → ℕ → ℝ → Prop
  | nil (s : ℕ) : Chain [] s (C*s^3)
  | cons {s t x : ℕ} {xs : List ℕ} {A U : ℝ} (hs : 1 ≤ s) (hst : s ≤ t)
       (block : E t x A) (tail : Chain xs s U) :
       Chain (x::xs) t (A + s*(x:ℝ)^2 - t*s + U)

def leading (C c : ℝ) (n : ℕ) := if n = 0 then C else c

structure Minima (V : ℕ → ℕ → ℝ) : Prop where
  attained : ∀ n t : ℕ, 1 ≤ t →
    ∃ xs, xs.length = n ∧ Chain E C xs t (V n t)
  lower : ∀ {xs t A}, 1 ≤ t → Chain E C xs t A → V xs.length t ≤ A

structure HeadEstimates : Prop where
  low : ∀ t x A, 1 ≤ t → E t x A → c*t^3 ≤ A
  high : ∀ t : ℕ, 1 ≤ t → ∃ A, E t 0 A ∧ A ≤ c*t^3 + 10*t
  peak : ∀ (n x : ℕ), ∃ N : ℕ, ∀ S : ℕ, N ≤ S →
    ∃ (t : ℕ) (A : ℝ), S ≤ t ∧ E t x A ∧
    3*leading C c n*S^2 ≤ (t:ℝ) ∧ (t:ℝ) ≤ 3*leading C c n*S^2+S ∧
    ∀ y B, E t y B → -(S:ℝ) ≤ B-A ∧
      (y ≠ x → (y:ℝ)^2 < 2*((x:ℝ)^2+2) → S*((x:ℝ)^2+2) ≤ B-A) ∧
      (y = x → 0 ≤ B-A)

variable {E C c} {V : ℕ → ℕ → ℝ}

theorem recursive_step (m : Minima E C V) (h : HeadEstimates E C c) (n : ℕ) :
    Step c (V (n+1)) (V n) := by
  constructor
  · intro t ht
    obtain ⟨xs,len,run⟩ := m.attained (n+1) t ht
    generalize he : V (n+1) t = v at *
    cases run with
    | nil => simp at len
    | @cons s t x ys A U hs hst blk tail =>
      have a := m.lower hs tail
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [len] at a
      refine ⟨s,hs,hst,?_⟩
      linarith [h.low t x A ht blk,show 0 ≤ s*(x:ℝ)^2 by positivity]
  · intro t s hs hst
    obtain ⟨ys,len,tail⟩ := m.attained n s hs
    obtain ⟨A,blk,hA⟩ := h.high t (hs.trans hst)
    have w := m.lower (hs.trans hst) (.cons hs hst blk tail)
    simp only [List.length_cons,len] at w
    norm_num at w
    linarith

theorem all_stable (m : Minima E C V) (h : HeadEstimates E C c)
    (hC : 100 ≤ C) (hc : 100 ≤ c) (n : ℕ) :
    Stable (leading C c n) (V n) := by
  induction n with
  | zero =>
    have val (t : ℕ) (ht : 1 ≤ t) : V 0 t = C*t^3 := by
      obtain ⟨xs,len,run⟩ := m.attained 0 t ht
      generalize he : V 0 t = v at run ⊢
      cases run with
      | nil => rfl
      | cons => simp at len
    intro s S hs hS
    rw [val s hs,val S hS]
    exact stable_terminal C s S hs hS
  | succ n ih =>
    have hlead : 100 ≤ leading C c n := by unfold leading; split <;> assumption
    exact stable_step hlead ih (recursive_step m h n)

/-- All competitors, all lengths and arbitrarily high scales. Only the
one-block estimates and attainment of the slice minima are hypotheses. -/
theorem chain_gap (m : Minima E C V) (h : HeadEstimates E C c)
    (hC : 100 ≤ C) (hc : 100 ≤ c) (xs : List ℕ) (g : ℝ) (hg : 0 ≤ g) :
    ∀ L : ℕ, ∃ t : ℕ, L ≤ t ∧ 1 ≤ t ∧ Chain E C xs t (V xs.length t) ∧
       ∀ ys B, ys.length = xs.length → Chain E C ys t B →
         ys ≠ xs → V xs.length t + g ≤ B := by
  induction xs with
  | nil =>
    intro L
    let t := L+1
    have ht : 1 ≤ t := by omega
    obtain ⟨ys,len,r⟩ := m.attained 0 t ht
    simp at len
    subst ys
    exact ⟨t,by omega,ht,r,by intros; simp_all⟩
  | cons x xs ih =>
    intro L
    obtain ⟨N,peak⟩ := h.peak xs.length x
    obtain ⟨P,hP⟩ := exists_nat_gt (g+4*((x:ℝ)^2+4))
    obtain ⟨S,hbound,hS,tail,hgap⟩ := ih (N+L+P)
    have hp : (P:ℝ) ≤ S := by exact_mod_cast (show P ≤ S by omega)
    have large : 4*((x:ℝ)^2+4) ≤ S := by linarith
    have pay : g ≤ S := by nlinarith
    obtain ⟨t,A,hst,blk,l,r,bounds⟩ := peak S (by omega)
    have ht := hS.trans hst
    have hlead : 100 ≤ leading C c xs.length := by unfold leading; split <;> assumption
    have hs := all_stable m h hC hc xs.length
    let R := A+S*(x:ℝ)^2-t*S+V xs.length S
    have run : Chain E C (x::xs) t R := .cons hS hst blk tail
    have best : ∀ ys B, List.length ys = (x::xs).length →
        Chain E C ys t B → R ≤ B ∧ (ys ≠ x::xs → R+g ≤ B) := by
      intro ys B len hy
      cases hy with
      | nil => simp at len
      | @cons s t y zs B U hs' hst' by' ty =>
        simp only [List.length_cons,Nat.succ.injEq] at len
        obtain ⟨lo,st,sa⟩ := bounds y B by'
        have u := m.lower hs' ty
        rw [len] at u
        constructor
        · simpa [R] using extend_gap hlead hs large hs' l r lo st sa
            (Nat.cast_nonneg (α := ℝ) S) u (by intro _ h'; subst s; simpa using u)
        · intro ne
          apply extend_gap hlead hs large hs' l r lo st sa pay u
          intro eq eq'
          subst s; subst y
          exact hgap zs U len ty (by intro e; subst zs; contradiction)
    obtain ⟨ys,len,hy⟩ := m.attained (x::xs).length t ht
    have eq := le_antisymm (m.lower ht run) (best _ _ len hy).1
    refine ⟨t,by omega,ht,?_,?_⟩
    · rw [eq]; exact run
    · intro zs v hn hv
      rw [eq]; exact (best _ _ hn hv).2

end
end Adjacent
