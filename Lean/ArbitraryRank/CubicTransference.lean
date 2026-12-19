import CubicLatticePivot

/-! If the vectors of sup norm at most 2^d fail to span the lattice,
there is a nonzero integer-valued functional of one-norm at most
2^d. The induction uses the number of remaining coordinates. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
variable {ι : Type} {A : Set (Space ι)} {v x : Space ι} {j : ι} {n : ℕ}

def Misses (A : Set (Space ι)) (n : ℕ) : Prop :=
  ∃ f : Form ι, (∃ x ∈ A, f x ≠ 0) ∧ ∀ x ∈ A, Fits x (2^n) → f x = 0

def Dual (A : Set (Space ι)) (n : ℕ) : Prop :=
  ∃ g : Form ι, StdL g ∧ (∃ x ∈ A, g x ≠ 0) ∧ (∀ x ∈ A, Zed (g x)) ∧
    ∀ (B : ℝ*) (x : Space ι), Fits x B → |g x| ≤ 2^n * B

theorem Shortest.back (p : Shortest A v j) (h : Discrete A) (hd : Dual (cut v j '' A) n) :
    Dual A (n+1) := by
  obtain ⟨g,hs,⟨_,⟨x,hx,rfl⟩,he⟩,hz,hg⟩ := hd
  refine ⟨g.comp (cut v j),?_,⟨x,hx,he⟩,fun y hy => hz _ ⟨y,hy,rfl⟩,?_⟩
  · intro y hy
    rw [LinearMap.comp_apply,eval]
    exact hs (hy.sub ((h.std p.mem).smul ((hy j).div (h.std p.mem j))))
  · intro B y hy
    rw [pow_succ,mul_assoc]
    exact hg _ _ (p.bound hy)

theorem Shortest.flat (p : Shortest A v j) (h : Discrete A) (hl : 1 ≤ |v j|)
    (he : ∀ x ∈ A, cut v j x = 0) : Dual A n := by
  let g := (v j)⁻¹ • coord j
  have hg (x) : g x = x j / v j := by simp [g,div_eq_mul_inv,mul_comm]
  refine ⟨g,?_,⟨v,p.mem,by rw [hg,div_self p.ne];exact one_ne_zero⟩,?_,?_⟩
  · intro x hx
    rw [hg]
    exact (hx j).div (h.std p.mem j)
  · intro x hx
    obtain ⟨k,hk,hx',hb⟩ := p.lift h hx (B := 0) (by rw [he x hx];intro i;simp)
    have hz : x - k • v = 0 := by
      by_contra hn
      obtain ⟨i,hi⟩ := p.least hx' hn
      linarith [hb i]
    have hh := congrFun hz j
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
    rwa [hg,sub_eq_zero.mp hh,mul_div_cancel_right₀ _ p.ne]
  · intro B y hy
    rw [hg,abs_div]
    exact ((div_le_self (abs_nonneg _) hl).trans (hy j)).trans
      (le_mul_of_one_le_left ((abs_nonneg _).trans (hy j)) (one_le_pow₀ (by norm_num)))

theorem Shortest.project (p : Shortest A v j) (h : Discrete A) (hm : Misses A (n+1)) :
    Dual A (n+1) ∨ Misses (cut v j '' A) n := by
  obtain ⟨f,⟨x,hx,hne⟩,hf⟩ := hm
  rw [pow_succ] at hf
  rcases le_or_gt |v j| (2^n * 2) with hs|hs
  · have hz := hf v p.mem (fun i => (p.peak i).trans hs)
    have he (x) : f (cut v j x) = f x := by rw [eval,map_sub,map_smul,hz,smul_zero,sub_zero]
    refine Or.inr ⟨f,⟨_,⟨x,hx,rfl⟩,by rwa [he]⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩ hb
    obtain ⟨k,-,hy',hb'⟩ := p.lift h hy hb
    have hh := hf _ hy' (fun i => (hb' i).trans (by linarith))
    rwa [he,← show f (y-k • v) = f y by rw [map_sub,map_smul,hz,smul_zero,sub_zero]]
  · by_cases he : ∀ y ∈ A, cut v j y = 0
    · exact Or.inl (p.flat h ((show (1:ℝ*) ≤ 2^n*2 by
        have := one_le_pow₀ (show (1:ℝ*) ≤ 2 by norm_num) (n := n)
        linarith).trans hs.le) he)
    push Not at he
    obtain ⟨y,hy,hn⟩ := he
    obtain ⟨i,hi⟩ : ∃ i, cut v j y i ≠ 0 := Function.ne_iff.mp hn
    refine Or.inr ⟨coord i,⟨_,⟨y,hy,rfl⟩,hi⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩ hb
    obtain ⟨k,-,hz',hb'⟩ := p.lift h hz hb
    have hh : z - k • v = 0 := by
      by_contra hn'
      obtain ⟨t,ht⟩ := p.least hz' hn'
      linarith [hb' t]
    rw [sub_eq_zero.mp hh,map_smul,p.kill,smul_zero,map_zero]

theorem transference [Fintype ι] (h : Discrete A) (s : Finset ι)
    (hs : ∀ x ∈ A, ∀ i, i ∉ s → x i = 0) (hm : Misses A s.card) : Dual A s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    obtain ⟨f,⟨x,hx,hne⟩,-⟩ := id hm
    obtain ⟨v,j,p⟩ := shortest h hx (by intro he;exact hne (by rw [he,map_zero]))
    have hj : j ∈ s := Classical.byContradiction fun hn => p.ne (hs _ p.mem j hn)
    rw [← Finset.card_erase_add_one hj] at hm ⊢
    rcases p.project h hm with hh|hh
    · exact hh
    apply p.back h
    refine ih _ (Finset.erase_ssubset hj) (p.discrete h) ?_ hh
    rintro _ ⟨y,hy,rfl⟩ i hi
    by_cases he : i = j
    · rw [he,p.zero]
    have hn : i ∉ s := fun ha => hi (Finset.mem_erase.mpr ⟨he,ha⟩)
    rw [eval,Pi.sub_apply,Pi.smul_apply,hs y hy i hn,hs _ p.mem i hn,smul_zero,sub_zero]

#print axioms transference
end CubicMin.Pivot
