import Squares.WeightedSection

/-!
All hard rational quadrics. The extra dimension and position of the
input wire are fixed before the ambient space and the constraint.
-/
noncomputable section
namespace Squares.One
open Joint MvPolynomial
variable {I : Type} {d : ℕ}

def level (D : Set (I → ℤ)) (P : MvPolynomial (Joint I d) ℤ) (B : Set ℤ) :=
  {z | base z ∈ D ∧ eval z P ∈ B}

structure Universal (D U : Set (I → ℤ)) (P : MvPolynomial (Joint I d) ℤ)
    (A : Prop) : Prop where
  degree : P.totalDegree ≤ 3
  section_iff : SectionOn D P ↔ A
  top_iff : SectionOn U P ↔ A
  exact_degree : A → ∃ w : Joint I d → Polynomial ℤ, (∀ y, base (evalVec y w) ∈ U) ∧
    eval₂Hom (Int.castRingHom (Polynomial ℤ)) w P = Polynomial.X ∧
    (∀ i, (w i).natDegree ≤ 3*d) ∧ (w (Readings.peak I d)).natDegree = 3*d
  image : ∀ y, (level D P {y}).Nonempty ↔ 0 ≤ y ∨ A
  fibre : ∀ y, (level D P {y}).Finite ↔ ¬ A
  unique : ¬ A → ∃! z, z ∈ level D P {0}
  unbounded : (∀ b : ℤ, ∃ z, base z ∈ D ∧ eval z P < b) ↔ A
  coercive : (∀ b, (level D P (Set.Iic b)).Finite) ↔ ¬ A

theorem Universal.negative {D U : Set (I → ℤ)} {P : MvPolynomial (Joint I d) ℤ}
    {A : Prop} (h : Universal D U P A) :
    (∃ z, base z ∈ D ∧ eval z P < 0) ↔ A := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact ((h.image _).mp ⟨z,hz,rfl⟩).resolve_left he.not_ge
  exact fun hu => (h.unbounded.mpr hu) 0

namespace Guard

theorem hard_family {A : ℕ → Prop} (ha : REPred A) :
    ∃ (d : ℕ) (i : Fin d), 2 ≤ d ∧
      ∀ {I : Type} [Fintype I] (Q : Guard I) (bd : Bool), ¬ Q.Easy bd →
        ∃ P : MvPolynomial (Joint I d) ℤ, P.totalDegree ≤ 3 ∧ ∀ n : ℕ,
          Universal (Q.region bd) (Q.top bd) (varying P i n) (A n) := by
  obtain ⟨d,e,hd,B,hB,h0⟩ := re_zero ha
  refine ⟨d,B.input,hd,fun {I} _ Q bd hard => ?_⟩
  obtain ⟨S,hs⟩ := readings_top hard
  obtain ⟨P,hp,he⟩ := S.polynomial B
  refine ⟨P,hp,fun n => ?_⟩
  rw [hB n]
  have eq (y) : level (Q.region bd) (varying P B.input n) {y} = S.fibre B n y := by
    ext z
    simp only [level,Readings.fibre,Readings.domain,Set.mem_ofPred_eq,he,Set.mem_singleton_iff]
  have sub (b) : level (Q.region bd) (varying P B.input n) (Set.Iic b) = S.sublevel B n b := by
    ext z
    simp only [level,Readings.sublevel,Readings.domain,Set.mem_ofPred_eq,he,Set.mem_Iic]
  refine ⟨varying_degree P hp _ _,S.section_iff hd h0 (he _) (Set.Subset.refl _) (fun x m =>
    (S.lift x m).1),S.section_iff hd h0 (he _) (fun _ h => h.1) hs,fun hn => ?_,
    fun y => by rw [eq]; exact S.image hd h0 _ _,fun y => by rw [eq]; exact S.fibres hd h0 _ _,
    fun hn => by rw [eq]; exact S.unique hd hn,?_,?_⟩
  · obtain ⟨w,hw,hp',hd'⟩ := S.right_inverse hd h0 hn (he _)
    refine ⟨w,fun y => ?_,hp',hd'⟩
    obtain ⟨x,m,hy⟩ := hw y
    rw [hy]
    exact hs x m
  · simp only [he]
    exact S.unbounded hd h0 _
  simp only [sub]
  exact S.sublevels hd h0 _

end Guard
end Squares.One
