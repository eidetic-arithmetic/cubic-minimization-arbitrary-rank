import CubicProofCodes

/-! Reindex the output of an arbitrary ordered-field projection on finite ordinals, preserving all strict and equality tests and cleanliness. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {m : ℕ} {M : Op (Fin m)} {d : SignDomain M}
  {s s' : PowerSystem (Fin m)}

structure Reindex (s s' : PowerSystem (Fin m)) where
  e : s.J ≃ s'.J
  strict : ∀ j, s.strict j = s'.strict (e j)
  same : ∀ j, Same (s.row j) (s'.row (e j))

theorem Reindex.pass (h : Reindex s s') (x) : s.Pass x ↔ s'.Pass x := by
  unfold PowerSystem.Pass
  exact h.e.forall_congr fun j => by rw [h.strict j,(h.same j).eval]

theorem Reindex.clean (h : Reindex s s') (hc : s'.Clean d) : s.Clean d := by
  constructor
  · intro j
    obtain ⟨i⟩ := hc.full (h.e j)
    exact ⟨(h.same j).e.symm i⟩
  · intro j i
    rw [(h.same j).a]
    exact hc.coeff _ _
  · intro j i k hik
    rw [(h.same j).l,(h.same j).l]
    exact hc.sep _ _ _ (fun he => hik ((h.same j).e.injective he))
  · intro j i
    rw [(h.same j).l]
    exact hc.avoid _ _

theorem system_all (D : Dialect) (s : PowerSystem (Fin m)) :
    ∃ r, Nonempty (Reindex (readSystem D m r) s) := by
  choose a ha using fun j => row_all D (s.row j)
  obtain ⟨r,e,he⟩ := listing fun i => Nat.pair (a i) (if s.strict i then 1 else 0)
  refine ⟨r,⟨e,?_,?_⟩⟩
  · change ∀ i : Fin (count r), strictAt r i = s.strict (e i)
    intro i
    simp only [strictAt,he,Nat.unpair_pair]
    cases s.strict (e i) <;> decide
  · change ∀ i : Fin (count r), Same (readRow D m (rowAt r i)) (s.row (e i))
    intro i
    rw [rowAt,he,Nat.unpair_pair]
    exact Classical.choice (ha _)

#print axioms Reindex.pass
#print axioms Reindex.clean
#print axioms system_all
end CubicMin.Machine.Powers
