import CubicPinnedQuartics

namespace CubicLexRationalHeight
open CubicDeformedBox CubicMomentRows CubicPinnedQuartics
variable {n : ℕ}

/-- Each coordinate minimizes over the zeros agreeing with all earlier coordinates. -/
def LexMin (q : Terms n) (a : V n) := ∀ (i : Fin n) (y : V n),y∈box n → eval q y=0 →
  (∀ j : Fin n,j.val < i.val → y j=a j) → a i≤y i

def growth : ℕ := 1000000000000

theorem grow (S : ℕ) : S+2*denBits S+3≤growth*(S+1) := by
  simp [growth,denBits] <;> omega

def level (k S : ℕ) := (growth+1)^k*(S+1)

theorem next_level (k S : ℕ) : level k S+2*denBits (level k S)+3≤level (k+1) S := by
  have g : 0<level k S := by unfold level; positivity
  have e : level (k+1) S=level k S*(growth+1) := by unfold level; rw [pow_succ]; ring
  rw [e]; simp [growth,denBits] <;> omega

theorem denominators (q : Terms n) (r : n≤4) (dq : Quartic q) (S : ℕ) (mass : weight q≤(2:ℤ)^S)
    (nn : ∀ y∈box n,0≤eval q y) (a : V n) (cube : a∈box n) (z : eval q a=0)
    (best : LexMin q a) (v : Fin n → ℚ) (eq : ∀ i,(v i:ℝ)=a i) :
    ∀ i,((v i).den:ℤ)≤(2:ℤ)^(level n S) := by
  have chain (k : ℕ) (hk : k≤n) : ∃ p : Terms n,Quartic p ∧ weight p≤(2:ℤ)^(level k S) ∧
      (∀ y∈box n,0≤eval p y) ∧ (∀ y∈box n,eval p y=0 ↔ eval q y=0 ∧ ∀ j : Fin n,j.val < k → y j=a j) ∧
      ∀ i : Fin n,i.val < k → ((v i).den:ℤ)≤(2:ℤ)^(level k S) := by
    induction k with
    | zero =>
      exact ⟨q,dq,mass.trans (pow_le_pow_right₀ (by decide) (by simp [level])),nn,by simp,by simp⟩
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      obtain ⟨p,deg,m,nonneg,zeros,prev⟩ := ih (by omega)
      have zz := (zeros a cube).mpr ⟨z,by simp⟩
      have b := minimum_den p r deg (level k S) m Set.univ isClosed_univ a ⟨cube,Set.mem_univ _⟩ zz
        (fun y h => nonneg y h.1) (by simp) i (fun y h zero => by
          have u := (zeros y h.1).mp zero; exact best i y h.1 u.1 u.2) (v i) (eq i)
      have lo : (0:ℚ)≤v i := by exact_mod_cast (show (0:ℝ)≤(v i:ℝ) by rw [eq]; exact cube.1 i)
      have hi : v i≤(1:ℚ) := by exact_mod_cast (show (v i:ℝ)≤1 by rw [eq]; exact cube.2 i)
      refine ⟨pin p i (v i),pin_degree p deg i _,(pin_mass p i _ _ _ m lo hi b).trans
        (pow_le_pow_right₀ (by decide) (next_level k S)),?_,?_,?_⟩
      · intro y hy; rw [pin_eval]; exact add_nonneg (nonneg y hy) (sq_nonneg _)
      · intro y hy; rw [pin_zero _ _ _ _ (nonneg y hy),zeros y hy,eq]
        constructor
        · rintro ⟨⟨zero,h⟩,v0⟩
          refine ⟨zero,fun j hj => ?_⟩
          by_cases same : j=i
          · simpa [same] using v0
          · have neq : j.val≠k := fun e => same (Fin.ext e)
            exact h j (by omega)
        · rintro ⟨zero,h⟩; exact ⟨⟨zero,fun j hj => h j (by omega)⟩,h i (Nat.lt_succ_self k)⟩
      · intro j hj
        have h := next_level k S
        by_cases same : j=i
        · rw [same]; exact b.trans (pow_le_pow_right₀ (by decide) (by omega))
        · have neq : j.val≠k := fun e => same (Fin.ext e)
          exact (prev j (by omega)).trans (pow_le_pow_right₀ (by decide) (by omega))
  obtain ⟨_,_,_,_,_,all⟩ := chain n le_rfl
  exact fun i => all i i.isLt

end CubicLexRationalHeight
