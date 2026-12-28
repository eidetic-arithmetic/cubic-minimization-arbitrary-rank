import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
Height progressions after the shears. The bottom function is arbitrary.
A is the abscissa type. V contains all lattice coordinates of the free block.
In a step of k periods the original vector changes by k times the fixed shift.
Rational objective and slope coefficients can be scaled together to integers.
-/
namespace Squares.One

structure Site (A V : Type) where
  x : A
  t : ℤ
  v : V

structure Stair (A V : Type) [AddCommGroup V] where
  bottom : A → ℤ
  period : ℤ
  positive : 1 ≤ period
  shift : V

namespace Stair

variable {A V : Type} [AddCommGroup V] (S : Stair A V)

def move (p : Site A V) (k : ℤ) : Site A V :=
  ⟨p.x,p.t + S.period*k,p.v + k • S.shift⟩

def domain := {p : Site A V | S.bottom p.x ≤ p.t}
def first := {p : Site A V | S.bottom p.x ≤ p.t ∧ p.t < S.bottom p.x + S.period}

theorem first_sub : S.first ⊆ S.domain := fun _ h => h.1

theorem reach (p : Site A V) {k : ℤ} (k0 : 0 ≤ k) (hk : S.bottom p.x ≤ p.t + k) :
    S.move p k ∈ S.domain := by
  change S.bottom p.x ≤ p.t + S.period*k
  have := le_mul_of_one_le_left k0 S.positive
  omega

theorem split (p : Site A V) (h : p ∈ S.domain) :
    ∃ q ∈ S.first, ∃ k : ℤ, 0 ≤ k ∧ S.move q k = p := by
  let d := p.t-S.bottom p.x
  let r := d % S.period
  let k := d / S.period
  have hp := S.positive
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hl : r < S.period := Int.emod_lt_of_pos _ (by omega)
  change S.bottom p.x ≤ p.t at h
  refine ⟨⟨p.x,S.bottom p.x + r,p.v-k • S.shift⟩,?_,k,?_,?_⟩
  · change S.bottom p.x ≤ S.bottom p.x + r ∧ S.bottom p.x + r < S.bottom p.x + S.period
    omega
  · exact Int.ediv_nonneg (sub_nonneg.mpr h) (by omega)
  · have ht : S.bottom p.x + r + S.period*k = p.t := by
      have := Int.emod_add_mul_ediv d S.period
      unfold r k d at *
      omega
    simp [move,ht]

end Stair

structure Vertical (A V : Type) [AddCommGroup V] extends Stair A V where
  val : Site A V → ℤ
  slope : Site A V → ℤ
  b : ℤ
  law : ∀ p k, val (toStair.move p k) = val p + slope p*k + b*k^2

namespace Vertical
variable {A V : Type} [AddCommGroup V] (F : Vertical A V)

def Has (S : Set (Site A V)) (h : ℤ) := ∃ p ∈ S, F.val p ≤ h
def Unbounded (S : Set (Site A V)) := ∀ h : ℤ, F.Has S h
def Coercive (S : Set (Site A V)) := ∀ h : ℤ, {p ∈ S | F.val p ≤ h}.Finite

theorem threshold (hb : 0 ≤ F.b) (hs : ∀ q ∈ F.first, 0 ≤ F.slope q) (h : ℤ) :
    F.Has F.domain h ↔ F.Has F.first h := by
  constructor
  · rintro ⟨p,hp,low⟩
    obtain ⟨q,hq,k,hk,rfl⟩ := F.split p hp
    rw [F.law] at low
    refine ⟨q,hq,?_⟩
    linarith only [low, mul_nonneg (hs _ hq) hk, mul_nonneg hb (sq_nonneg k)]
  · rintro ⟨p,hp,low⟩
    exact ⟨p,F.first_sub hp,low⟩

theorem coercive (hb : 0 ≤ F.b) (hs : ∀ q ∈ F.first, 0 ≤ F.slope q)
    (strict : ∀ q ∈ F.first, 0 < F.slope q ∨ 0 < F.b) :
    F.Coercive F.domain ↔ F.Coercive F.first := by
  refine ⟨fun h m => (h m).subset (fun _ hz => ⟨F.first_sub hz.1,hz.2⟩), ?_⟩
  intro h m
  let copies (q : Site A V) := (F.move q) '' Set.Icc (0:ℤ) (m-F.val q)
  have all := (h m).biUnion (t := copies)
    (fun q _ => (Set.finite_Icc (0:ℤ) (m-F.val q)).image (F.move q))
  apply all.subset
  rintro p ⟨hp,low⟩
  obtain ⟨q,hq,k,hk,rfl⟩ := F.split p hp
  rw [F.law] at low
  have inc : k ≤ F.slope q*k + F.b*k^2 := by
    rcases strict q hq with ha|ha
    · exact (le_mul_of_one_le_left hk ha).trans (le_add_of_nonneg_right
        (mul_nonneg hb (sq_nonneg k)))
    · have hk2 : k ≤ k^2 := by
        by_cases h : k = 0
        · simp [h]
        · rw [sq]; exact le_mul_of_one_le_left hk (by omega)
      exact (hk2.trans (le_mul_of_one_le_left (sq_nonneg k) ha)).trans
        (le_add_of_nonneg_left (mul_nonneg (hs _ hq) hk))
  have memb : q ∈ {q ∈ F.first | F.val q ≤ m} := ⟨hq,by omega⟩
  exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨memb,k,⟨hk,by omega⟩,rfl⟩⟩

theorem negative (hb : F.b = 0) {p : Site A V} (h : F.slope p < 0) :
    F.Unbounded F.domain := by
  intro L
  let k := max 0 (max (F.bottom p.x-p.t) (F.val p-L))
  have h0 : 0 ≤ k := le_max_left _ _
  have h1 : F.bottom p.x-p.t ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : F.val p-L ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨F.move p k,F.reach p h0 (by omega),?_⟩
  rw [F.law,hb]
  have := mul_le_mul_of_nonneg_right (show F.slope p ≤ -1 by omega) h0
  linarith only [h2,this]

theorem nonpositive (hb : F.b = 0) {p : Site A V} (h : F.slope p ≤ 0) :
    ¬ F.Coercive F.domain := by
  intro co
  obtain ⟨L,hL⟩ := ((co (F.val p)).image Site.t).bddAbove
  let k := max 0 (max (F.bottom p.x-p.t) (L+1-p.t))
  have h0 : 0 ≤ k := le_max_left _ _
  have h1 : F.bottom p.x-p.t ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : L+1-p.t ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  have low : F.val (F.move p k) ≤ F.val p := by
    rw [F.law,hb]
    linarith only [mul_nonpos_of_nonpos_of_nonneg h h0]
  have high : L < (F.move p k).t := by
    change L < p.t + F.period*k
    have := le_mul_of_one_le_left h0 F.positive
    omega
  exact high.not_ge (hL ⟨_,⟨F.reach p h0 (by omega),low⟩,rfl⟩)

/-- The slope is tested on the unrestricted grid. No residue restriction on
the abscissa or the starting height occurs in either statement. -/
theorem linear_unbounded (hb : F.b = 0) :
    F.Unbounded F.domain ↔ (∃ p, F.slope p < 0) ∨ F.Unbounded F.first := by
  constructor
  · intro h
    by_cases neg : ∃ p, F.slope p < 0
    · exact Or.inl neg
    push Not at neg
    exact Or.inr (fun m => (F.threshold hb.ge (fun p _ => neg p) m).mp (h m))
  · rintro (⟨p,hp⟩|h)
    · exact F.negative hb hp
    intro m
    obtain ⟨p,hp,low⟩ := h m
    exact ⟨p,F.first_sub hp,low⟩

theorem linear_coercive (hb : F.b = 0) :
    F.Coercive F.domain ↔ (∀ p, 0 < F.slope p) ∧ F.Coercive F.first := by
  constructor
  · intro co
    refine ⟨fun p => lt_of_not_ge (fun h => F.nonpositive hb h co), ?_⟩
    exact fun m => (co m).subset (fun _ hz => ⟨F.first_sub hz.1,hz.2⟩)
  · rintro ⟨h,co⟩
    exact (F.coercive hb.ge (fun q _ => (h q).le) (fun q _ => Or.inl (h q))).mpr co

end Vertical
end Squares.One
