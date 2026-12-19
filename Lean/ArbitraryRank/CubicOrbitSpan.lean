import CubicTrials

/-! An explicit finite list of transformations for simultaneous
avoidance. On a union of m hyperplanes in dimension n, words of length
at most n^m suffice, independently of the point and of the hyperplanes. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open scoped Classical
open Module
variable {ι σ : Type} {s : Finset (Op ι)} {r b : ℕ} {x : Space ι} {A B : Op ι}

def words (s : Finset (Op ι)) : ℕ → Finset (Op ι)
  | 0 => {LinearMap.id}
  | n+1 => words s n ∪ s.biUnion (fun g => (words s n).image (fun a => g.comp a))

theorem words_succ : A ∈ words s (r+1) ↔
    A ∈ words s r ∨ ∃ g ∈ s, ∃ a ∈ words s r, g.comp a = A := by
  simp only [words,Finset.mem_union,Finset.mem_biUnion,Finset.mem_image]

theorem words_mono (h : r ≤ b) : words s r ⊆ words s b := by
  intro g hg
  induction h with
  | refl => exact hg
  | step _ ih => exact words_succ.mpr (.inl ih)

def Generated (s : Finset (Op ι)) (A : Op ι) : Prop := ∃ b, A ∈ words s b

theorem words_induction {p : Op ι → Prop} (h : A ∈ words s b) (hi : p LinearMap.id)
    (hc : ∀ g ∈ s, ∀ a, p a → p (g.comp a)) : p A := by
  induction b generalizing A with
  | zero => simpa only [show A = LinearMap.id from Finset.mem_singleton.mp h] using hi
  | succ b ih =>
    rcases words_succ.mp h with h|⟨g,hg,a,ha,rfl⟩
    · exact ih h
    · exact hc g hg a (ih ha)

namespace OrbitSpan
variable [Fintype ι] [Fintype σ]

def power (σ : Type) [Fintype σ] (x : Space ι) : Space (σ → ι) :=
  fun j => ∏ i, x (j i)

def test (l : σ → Form ι) : Form (σ → ι) :=
  ∑ j : σ → ι, (∏ i, l i (unitV (j i))) • coord j

theorem eval (l : σ → Form ι) (x : Space ι) : test l (power σ x) = ∏ i, l i x := by
  have he (i) : l i x = ∑ j, l i (unitV j) * x j := by
    rw [Form.expand];exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  simp only [test,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,coord_apply,power]
  simp_rw [he]
  rw [Fintype.prod_sum (κ := fun _ => ι)]
  exact Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm

def action (σ : Type) [Fintype σ] (g : Op ι) : Op (σ → ι) :=
  LinearMap.pi fun j => test (fun i => (coord (j i)).comp g)

theorem apply (g : Op ι) (x : Space ι) : action σ g (power σ x) = power σ (g x) :=
  funext fun j => eval (fun i => (coord (j i)).comp g) x

def stage (σ : Type) [Fintype σ] (s : Finset (Op ι)) (x : Space ι) (r : ℕ) :
    Submodule ℝ* (Space (σ → ι)) :=
  Submodule.span ℝ* {y | ∃ a ∈ words s r, power σ (a x) = y}

omit [Fintype ι] in
theorem mono (h : r ≤ b) : stage σ s x r ≤ stage σ s x b := by
  apply Submodule.span_mono
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,words_mono h ha,rfl⟩

omit [Fintype ι] in
theorem member (h : A ∈ words s r) : power σ (A x) ∈ stage σ s x r :=
  Submodule.subset_span ⟨_,h,rfl⟩

theorem stop (σ : Type) [Fintype σ] (s : Finset (Op ι)) (x : Space ι) :
    ∃ r ≤ Fintype.card ι ^ Fintype.card σ, stage σ s x (r+1) ≤ stage σ s x r := by
  let n := Fintype.card ι ^ Fintype.card σ
  by_contra! hn
  have hd (m) (hm : m ≤ n+1) : m ≤ finrank ℝ* (stage σ s x m) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have he := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (mono (Nat.le_succ m)) (hn m (Nat.le_of_succ_le_succ hm)))
      exact Nat.succ_le_of_lt ((ih ((Nat.le_succ m).trans hm)).trans_lt he)
  have hh := (hd (n+1) le_rfl).trans (stage σ s x (n+1)).finrank_le
  rw [finrank_pi,Fintype.card_fun] at hh
  exact Nat.not_succ_le_self _ hh

theorem covers (σ : Type) [Fintype σ] (h : Generated s A) :
    power σ (A x) ∈ stage σ s x (Fintype.card ι ^ Fintype.card σ) := by
  obtain ⟨r,hr,he⟩ := stop σ s x
  obtain ⟨b,hb⟩ := h
  apply mono hr
  apply words_induction (p := fun a => power σ (a x) ∈ stage σ s x r) hb
  · exact member (words_mono (Nat.zero_le r) (Finset.mem_singleton_self _))
  intro g hg a ha
  have hl : stage σ s x r ≤ (stage σ s x r).comap (action σ g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    change action σ g (power σ (u x)) ∈ stage σ s x r
    rw [apply];exact he (member (A := g.comp u) (words_succ.mpr (.inr ⟨g,hg,u,hu,rfl⟩)))
  have hh : action σ g (power σ (a x)) ∈ stage σ s x r := hl ha
  rw [apply] at hh
  exact hh

theorem avoid (l : σ → Form ι) (h : Generated s A) (hx : ∀ i, l i (A x) ≠ 0) :
    ∃ B ∈ words s (Fintype.card ι ^ Fintype.card σ), ∀ i, l i (B x) ≠ 0 := by
  by_contra! hn
  have hh : stage σ s x (Fintype.card ι ^ Fintype.card σ) ≤ LinearMap.ker (test l) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    change test l (power σ (g x)) = 0
    rw [eval]
    obtain ⟨i,hi⟩ := hn _ hg
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have h0 : test l (power σ (A x)) = 0 := hh (covers σ h)
  rw [eval] at h0
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)) h0

end OrbitSpan
#print axioms OrbitSpan.avoid
end CubicMin
