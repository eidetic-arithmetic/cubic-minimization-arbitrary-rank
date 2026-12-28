import Squares.FullTail

/-!
For the entire half-line, a minimum is attained unless an integral
polynomial path tends to minus infinity. In the bounded case an infinite
sublevel has an injective integral polynomial path of constant value.
-/
noncomputable section
namespace Squares.One.Problem
open Polynomial Filter Set

variable {I : Type} [Fintype I] (Q : Problem I)

def Unbounded := ∀ m : ℤ, ∃ x ≥ 0, ∃ z, Q.val x z < m
def Attained := ∃ a ≥ 0, ∃ u, ∀ x ≥ 0, ∀ z, Q.val a u ≤ Q.val x z
def Coercive := ∀ m, {p : ℤ × (I → ℤ) | 0 ≤ p.1 ∧ Q.val p.1 p.2 ≤ m}.Finite

variable {Q}

theorem Escapes.unbounded (h : Q.Escapes) : Q.Unbounded := by
  obtain ⟨a,s,ha,hs,v,hv⟩ := h
  intro m
  obtain ⟨t,ht,hm⟩ := ((eventually_ge_atTop 0).and (hv m)).exists
  exact ⟨_,add_nonneg ha (mul_nonneg hs ht),_,hm⟩

theorem attained (h : ¬ Q.Escapes) : Q.Attained := by
  obtain ⟨m,hm⟩ := (lower_tail h).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  let S := Ico (0 : ℤ) N
  have hs : S.Finite := finite_Ico _ _
  have small : ∀ᶠ k in atBot, ∀ x ∈ S, Q.Above k x := by
    apply hs.eventually_all.mpr
    intro x hx
    obtain ⟨z,hz⟩ := (fixed Q.symm Q.b Q.pos x).resolve_left (no_fall h hx.1)
    filter_upwards [eventually_lt_atBot (Q.val x z)] with k hk
    exact fun w => hk.trans_le (add_le_add_left (hz w) _)
  obtain ⟨k,hk,hkm⟩ := (small.and (eventually_le_atBot m)).exists
  let V := fun c => ∃ x ≥ 0, ∃ z, Q.val x z = c
  have bd : ∃ k, ∀ c, V c → k ≤ c := by
    refine ⟨k,?_⟩
    rintro _ ⟨x,hx,z,rfl⟩
    rcases lt_or_ge x N with hl|hr
    · exact (hk x ⟨hx,hl⟩ z).le
    exact hkm.trans (hN x hr z).le
  obtain ⟨_,⟨a,ha,u,rfl⟩,hw⟩ := Int.exists_least_of_bdd bd ⟨_,0,le_rfl,0,rfl⟩
  exact ⟨a,ha,u,fun x hx z => hw _ ⟨x,hx,z,rfl⟩⟩

theorem Attained.bounded (h : Q.Attained) : ¬Q.Unbounded := by
  obtain ⟨a,_,u,hu⟩ := h
  intro bad
  obtain ⟨x,hx,z,hz⟩ := bad (Q.val a u)
  exact hz.not_ge (hu x hx z)

theorem unbounded_iff (Q : Problem I) : Q.Unbounded ↔ Q.Escapes := by
  refine ⟨fun h => ?_,Escapes.unbounded⟩
  by_contra hn
  exact (attained hn).bounded h

theorem Coercive.bounded (h : Q.Coercive) : ¬ Q.Unbounded := by
  obtain ⟨k,hk⟩ := bddBelow_def.mp
    (((h 0).image (fun p => Q.val p.1 p.2)).bddBelow)
  intro bad
  obtain ⟨x,hx,z,hz⟩ := bad (min k 0)
  exact (lt_min_iff.mp hz).1.not_ge (hk _ ⟨(x,z),⟨hx,(lt_min_iff.mp hz).2.le⟩,rfl⟩)

theorem Coercive.no_flat (h : Q.Coercive) : ¬ Q.Flat := by
  rintro ⟨a,s,ha,hs,v,m,hi,he⟩
  have fin : (Ici (0 : ℤ)).Finite := Set.Finite.of_injOn
    (t := {p : ℤ × (I → ℤ) | 0 ≤ p.1 ∧ Q.val p.1 p.2 ≤ m})
    (f := fun t => (a+s*t,evalVec t v))
    (fun t ht => ⟨add_nonneg ha (mul_nonneg hs ht),(he t ht).le⟩) hi.injOn (h m)
  obtain ⟨k,hk⟩ := bddAbove_def.mp fin.bddAbove
  have := hk (max 0 (k+1)) (le_max_left (0 : ℤ) (k+1))
  omega

theorem coercive_iff (Q : Problem I) : Q.Coercive ↔ ¬ Q.Escapes ∧ ¬ Q.Flat := by
  refine ⟨fun h => ⟨fun u => h.bounded u.unbounded, h.no_flat⟩,?_⟩
  rintro ⟨hu,hf⟩ m
  obtain ⟨N,hN⟩ := eventually_atTop.mp (high_tail hu hf m)
  let small := fun x : ℤ => {z | cost Q.H Q.b Q.d x z ≤ m-eval x Q.c}
  have fin (x : ℤ) (hx : x ∈ Ico (0 : ℤ) N) : (small x).Finite :=
    fixed_finite Q.symm Q.pos (no_fall hu hx.1) (no_constant hf hx.1) _
  let pieces := fun x => (fun z => (x,z)) '' small x
  apply ((finite_Ico 0 N).biUnion (t := pieces) (fun x hx => (fin x hx).image _)).subset
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  have lt : x < N := lt_of_not_ge fun he => (hN x he z).not_ge hz
  exact mem_biUnion (show x ∈ Ico 0 N from ⟨hx,lt⟩)
    (show (x,z) ∈ pieces x from ⟨z,le_sub_iff_add_le.mpr hz,rfl⟩)

/-- Complete escape trichotomy for an arbitrary finite number of free
coordinates and arbitrary integer polynomial coefficients. -/
theorem global_cases (Q : Problem I) :
    (Q.Unbounded ∧ Q.Escapes) ∨
      (Q.Attained ∧ Q.Flat ∧ ¬ Q.Coercive) ∨
      (Q.Attained ∧ Q.Coercive) := by
  by_cases h : Q.Escapes
  · exact Or.inl ⟨h.unbounded,h⟩
  by_cases k : Q.Flat
  · exact Or.inr (Or.inl ⟨attained h,k,fun c => c.no_flat k⟩)
  exact Or.inr (Or.inr ⟨attained h,(coercive_iff Q).mpr ⟨h,k⟩⟩)

end Squares.One.Problem
