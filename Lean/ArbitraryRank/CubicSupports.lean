import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite

/-!
# The finite reflection lemma for supports of singular spaces

This file treats the finite permutation argument of `triples.tex` on
an arbitrary finite index type. The algebraic construction of the
spaces, the group, and their supports is separate.
-/

set_option autoImplicit false

namespace CubicSupports
open Equiv
variable {ι : Type*}

/-- A permutation group with a conjugacy-stable family of involutions.
There can be more than one involution at a given index. -/
structure Family (ι : Type*) where
  group : Subgroup (Perm ι)
  atCenter : ι → Perm ι → Prop
  available : ∀ i, ∃ a, atCenter i a
  inside : ∀ {i a}, atCenter i a → a ∈ group
  invol : ∀ {i a}, atCenter i a → Function.Involutive a
  fixed : ∀ {i a}, atCenter i a → ∀ x, a x = x ↔ x = i
  conjugate : ∀ {i a}, atCenter i a → ∀ g ∈ group, atCenter (g i) (g * a * g⁻¹)

/-- If a support contains a point and its reflection, it contains the center. -/
def Closed (R : Family ι) (A : Set ι) : Prop :=
  ∀ ⦃i a⦄, R.atCenter i a → ∀ ⦃x⦄, x ∈ A → a x ∈ A → i ∈ A

variable {R : Family ι} {i j : ι} {a b : Perm ι} {A : Set ι}

private theorem inv_self (ha : R.atCenter i a) : a⁻¹ = a :=
  inv_eq_of_mul_eq_one_right (Equiv.Perm.ext (R.invol ha))

/-- Powers of the product orbiting the second center are inverted by the
second involution. -/
private theorem reflect (ha : R.atCenter i a) (hb : R.atCenter j b) (n : ℤ) :
    b (((a * b) ^ n) j) = ((a * b) ^ (-n)) j := by
  have h : SemiconjBy b (a * b) (a * b)⁻¹ := by
    change b * (a * b) = (a * b)⁻¹ * b
    rw [mul_inv_rev, inv_self ha, inv_self hb, mul_assoc]
  have e : b * (a * b) ^ n = (a * b) ^ (-n) * b := by
    rw [zpow_neg, ← inv_zpow]
    exact h.zpow_right n
  rw [← Perm.mul_apply, e, Perm.mul_apply, (R.fixed hb j).mpr rfl]

/-- Doubling is injective on the product orbit. A point of order two
would give a second fixed point of the second involution. -/
private theorem cancel_double (ha : R.atCenter i a) (hb : R.atCenter j b)
    {m n : ℤ} (h : ((a * b) ^ (m + m)) j = ((a * b) ^ (n + n)) j) :
    ((a * b) ^ m) j = ((a * b) ^ n) j := by
  let r := a * b
  have shift {x y : ℤ} (e : (r ^ x) j = (r ^ y) j) (z : ℤ) :
      (r ^ (z + x)) j = (r ^ (z + y)) j := by
    rw [zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, e]
  have e := shift h (-m - n)
  rw [show -m - n + (m + m) = m - n by omega,
      show -m - n + (n + n) = -(m - n) by omega] at e
  have f : (r ^ (m - n)) j = j :=
    (R.fixed hb _).mp ((reflect ha hb (m - n)).trans e.symm)
  have e' := shift (y := 0) (by simpa using f : (r ^ (m - n)) j = (r ^ (0:ℤ)) j) n
  rw [show n + (m - n) = m by omega, add_zero] at e'
  exact e'

variable [Finite ι]

/-- Repeated doubling on this orbit returns to every starting point. -/
private theorem doubling_period (ha : R.atCenter i a) (hb : R.atCenter j b) (t : ℤ) :
    ∃ k : ℕ, ((a * b) ^ ((fun x : ℤ => x + x)^[k+1] t)) j = ((a * b) ^ t) j := by
  let d := fun x : ℤ => x + x
  let u := fun n : ℕ => ((a * b) ^ (d^[n] t)) j
  have reduce : ∀ n m : ℕ, n < m → u n = u m → ∃ k : ℕ, u (k+1) = u 0 := by
    intro n
    induction n with
    | zero =>
      rintro (_ | m) h e
      · omega
      · exact ⟨m,e.symm⟩
    | succ n ih =>
      rintro (_ | m) h e
      · omega
      · apply ih m (by omega)
        unfold u at *
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
        exact cancel_double ha hb e
  obtain ⟨m,n,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite u
  rcases lt_or_gt_of_ne ne with h | h
  · exact reduce m n h e
  · exact reduce n m h e.symm

/-- Some half-step from the second center is the first center. -/
theorem centers_on_orbit (ha : R.atCenter i a) (hb : R.atCenter j b) :
    ∃ t : ℤ, ((a * b) ^ t) j = i ∧ ((a * b) ^ (t + t)) j = a j := by
  obtain ⟨k,e⟩ := doubling_period ha hb 1
  rw [Function.iterate_succ_apply', zpow_one, Perm.mul_apply, (R.fixed hb j).mpr rfl] at e
  let t := (fun x : ℤ => x + x)^[k] 1
  refine ⟨t, (R.fixed ha _).mp ?_, e⟩
  have eq : ((a * b) ^ (t + t)) j = ((a * b) ^ (1 : ℤ)) j := by
    rw [zpow_one, Perm.mul_apply, (R.fixed hb j).mpr rfl]
    exact e
  have p := congrArg ((a * b) ^ (-t)) eq
  change ((a * b) ^ (-t)) (((a * b) ^ (t + t)) j) = _ at p
  rw [← Perm.mul_apply, ← zpow_add, show -t + (t + t) = t by omega,
      ← Perm.mul_apply, ← zpow_add, add_comm (-t), zpow_add, zpow_one,
      Perm.mul_apply, Perm.mul_apply, ← reflect ha hb, R.invol hb] at p
  exact p.symm

/-- A support is stable under every allowed involution centered in it. -/
theorem reflect_mem (hA : Closed R A) (ha : R.atCenter i a)
    (hi : i ∈ A) (hj : j ∈ A) : a j ∈ A := by
  obtain ⟨b,hb⟩ := R.available j
  obtain ⟨t,ht,ht'⟩ := centers_on_orbit ha hb
  have half (z : ℤ) (h : ((a * b) ^ (z + z)) j ∈ A) : ((a * b) ^ z) j ∈ A := by
    apply hA (R.conjugate hb _ (R.group.zpow_mem
      (R.group.mul_mem (R.inside ha) (R.inside hb)) z)) hj
    rw [Perm.mul_apply, Perm.mul_apply, ← zpow_neg, reflect ha hb, neg_neg,
        ← Perm.mul_apply, ← zpow_add]
    exact h
  let d := fun x : ℤ => x + x
  have down : ∀ k : ℕ, ((a * b) ^ (d^[k+1] t)) j ∈ A → a j ∈ A := by
    intro k
    induction k with
    | zero =>
      intro h
      rw [← ht']
      exact h
    | succ k ih =>
      intro h
      apply ih
      apply half
      rw [Function.iterate_succ_apply' d (k+1)] at h
      exact h
  obtain ⟨k,hk⟩ := doubling_period ha hb t
  apply down k
  rw [show ((a * b) ^ (d^[k+1] t)) j = _ from hk, ht]
  exact hi

theorem reflection (hA : Closed R A) (ha : R.atCenter i a)
    (hi : i ∈ A) : a '' A = A := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact reflect_mem hA ha hi hx
  · intro x hx
    exact ⟨a x, reflect_mem hA ha hi hx, R.invol ha x⟩


/-- Three nonempty, pairwise disjoint, closed supports covering the indices. -/
structure Parts (R : Family ι) (A B C : Set ι) : Prop where
  left : Closed R A
  middle : Closed R B
  right : Closed R C
  ne : A.Nonempty
  ne' : B.Nonempty
  ne'' : C.Nonempty
  ab : Disjoint A B
  bc : Disjoint B C
  ca : Disjoint C A
  cover : ∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ C

namespace Parts
variable {B C D E : Set ι}

omit [Finite ι] in
theorem cycle (p : Parts R A B C) : Parts R B C A := by
  refine ⟨p.middle, p.right, p.left, p.ne', p.ne'', p.ne, p.bc, p.ca, p.ab, ?_⟩
  intro x
  rcases p.cover x with h | h | h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)

omit [Finite ι] in
theorem exchange (p : Parts R A B C) : Parts R A C B := by
  refine ⟨p.left, p.right, p.middle, p.ne, p.ne'', p.ne', p.ca.symm, p.bc.symm,
    p.ab.symm, ?_⟩
  intro x
  exact (or_congr Iff.rfl or_comm).mp (p.cover x)

theorem move (p : Parts R A B C) (ha : R.atCenter i a) (hi : i ∈ C)
    (hj : j ∈ A) : a j ∈ B := by
  rcases p.cover (a j) with h | h | h
  · exact False.elim (Set.disjoint_left.mp p.ca hi (p.left ha hj h))
  · exact h
  · have h' := reflect_mem p.right ha hi h
    rw [R.invol ha] at h'
    exact False.elim (Set.disjoint_left.mp p.ca h' hj)

/-- The two parts away from the center are exchanged. -/
theorem swap (p : Parts R A B C) (ha : R.atCenter i a) (hi : i ∈ C) :
    a '' A = B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact p.move ha hi hx
  · intro x hx
    exact ⟨a x, p.cycle.exchange.move ha hi hx, R.invol ha x⟩

theorem card_eq (p : Parts R A B C) : A.ncard = B.ncard := by
  obtain ⟨x,hx⟩ := p.ne''
  obtain ⟨g,hg⟩ := R.available x
  rw [← p.swap hg hx, Set.ncard_image_of_injective _ g.injective]

/-- Each part has one third of the indices. -/
theorem thirds (p : Parts R A B C) : 3 * A.ncard = Nat.card ι := by
  have all : A ∪ B ∪ C = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, or_assoc]
    exact p.cover x
  have sep : Disjoint (A ∪ B) C := disjoint_sup_left.mpr ⟨p.ca.symm, p.bc⟩
  rw [← Set.ncard_univ, ← all, Set.ncard_union_eq sep, Set.ncard_union_eq p.ab,
    ← p.cycle.card_eq, ← p.card_eq]
  omega

omit [Finite ι] in
theorem last_eq (p : Parts R A B C) (q : Parts R A B D) : C = D := by
  have incl {U V : Set ι} (s : Parts R A B U) (t : Parts R A B V) : U ⊆ V := by
    intro x hx
    exact ((t.cover x).resolve_left
      (Set.disjoint_left.mp s.ca hx)).resolve_left (Set.disjoint_left.mp s.bc.symm hx)
  exact Set.Subset.antisymm (incl p q) (incl q p)

/-- A partition into three supports is determined by any one of them. -/
theorem unique (p : Parts R A B C) (q : Parts R A D E) :
    (B = D ∧ C = E) ∨ (B = E ∧ C = D) := by
  obtain ⟨x,hx⟩ := p.ne''
  obtain ⟨g,hg⟩ := R.available x
  rcases (q.cover x).resolve_left (Set.disjoint_left.mp p.ca hx) with h | h
  · have e := (p.swap hg hx).symm.trans (q.exchange.swap hg h)
    subst E
    exact .inr ⟨rfl, p.last_eq q.exchange⟩
  · have e := (p.swap hg hx).symm.trans (q.swap hg h)
    subst D
    exact .inl ⟨rfl, p.last_eq q⟩

end Parts

/-- Given the geometric extension of maximal supports to triples, every
support has at most one third of the indices. -/
theorem support_bound {S : Set (Set ι)} (h : A ∈ S)
    (extend : ∀ B ∈ S, (∀ C ∈ S, B ⊆ C → C ⊆ B) → ∃ D E, Parts R B D E) :
    3 * A.ncard ≤ Nat.card ι := by
  obtain ⟨B,hAB,hB,maxB⟩ := (Set.toFinite S).exists_le_maximal h
  obtain ⟨D,E,p⟩ := extend B hB (fun _ hC hBC => maxB hC hBC)
  rw [← p.thirds]
  exact Nat.mul_le_mul_left _ (Set.ncard_le_ncard hAB)

#print axioms centers_on_orbit
#print axioms reflection
#print axioms Parts.swap
#print axioms Parts.thirds
#print axioms Parts.unique
#print axioms support_bound


end CubicSupports

