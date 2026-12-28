import Squares.GuardEval

/-!
Unimodular changes of variables in rectangular notation. Index types
on the two sides can differ. It suffices to check two inverse identities
on integer unit vectors.
-/

namespace Squares.One.Search
open Set
abbrev Columns (J I : Type) := J → I → ℤ

namespace Columns
variable {I J : Type}

def act [Fintype J] (M : Columns J I) : (J → ℤ) →ₗ[ℤ] (I → ℤ) where
  toFun z := ∑ j, z j • M j
  map_add' v w := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c z := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.smul_sum,mul_smul]

def route [Fintype J] (M : Columns J I) : Route J I :=
  Route.ofAdd (act M) (by intros; simp)

theorem represents [Fintype J] [DecidableEq J] (g : (J → ℤ) →ₗ[ℤ] (I → ℤ)) :
    act (fun j => g (unitZ j)) = g := by
  apply LinearMap.ext
  intro z
  change ∑ j, z j • g (unitZ j) = g z
  conv_rhs => rw [← expandZ z,map_sum]
  exact Finset.sum_congr rfl fun _ _ => (map_smul g _ _).symm

theorem of_add [Fintype J] [DecidableEq J] (g : (J → ℤ) → I → ℤ)
    (add : ∀ v w, g (v+w) = g v + g w) :
    ∃ M : Columns J I, ∀ z, act M z = g z := by
  let a : (J → ℤ) →+ (I → ℤ) := ⟨⟨g,add_left_cancel
    (show g 0 + g 0 = g 0 + 0 by rw [← add,add_zero,add_zero])⟩,add⟩
  let f := a.toIntLinearMap
  exact ⟨fun j => f (unitZ j),fun z => by rw [represents]; rfl⟩

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def supply (J I : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Supply (Columns J I) := ((Supply.coded ℤ).vec I).vec J

def Check (M : Columns J I) (N : Columns I J) :=
  (∀ j, act N (act M (unitZ j)) = unitZ j) ∧
  (∀ i, act M (act N (unitZ i)) = unitZ i)

instance (M : Columns J I) (N : Columns I J) : Decidable (Check M N) := by
  unfold Check; infer_instance

omit [DecidableEq I] in
theorem inverse {M : Columns J I} {N : Columns I J}
    (h : ∀ j, act N (act M (unitZ j)) = unitZ j) : Function.LeftInverse (act N) (act M) := by
  intro z
  conv_lhs => rw [← expandZ z,map_sum,map_sum]
  simp only [map_smul,h,expandZ]

theorem criterion (M : Columns J I) :
    (∃ N, Check M N) ↔ Function.Bijective (act M) := by
  constructor
  · rintro ⟨N,h,k⟩
    exact ⟨(inverse h).injective,(inverse k).surjective⟩
  intro h
  let e := LinearEquiv.ofBijective (act M) h
  refine ⟨fun i => e.symm.toLinearMap (unitZ i),?_⟩
  unfold Check
  rw [represents]
  exact ⟨fun j => e.symm_apply_apply _,fun i => e.apply_symm_apply _⟩

def reversible (M : Columns J I) : Seek (Function.Bijective (act M)) :=
  ((supply I J).some fun N => Seek.check (Check M N)).iff (criterion M)

end Columns
end Squares.One.Search
