import Squares.Cylinders

/-!
Completeness of the finite-box certificate. Take a basis of the actual
integral image of the rational form, split the resulting surjection, and
choose a basis of its kernel. This argument supplies no runtime oracle.
-/

namespace Squares.One.Search.Cylinder
open Set Columns
variable {I K : Type} [Fintype I] [Fintype K]

theorem split (L : (I → ℤ) →ₗ[ℤ] (K → ℤ)) (onto : Function.Surjective L)
    [DecidableEq K] :
    ∃ n : ℕ, ∃ M : Columns (K ⊕ Fin n) I, Function.Bijective (act M) ∧
      ∀ z, L (act M z) = first z := by
  let s := L.splittingOfFunOnFintypeSurjective onto
  have inv : Function.LeftInverse L s := L.leftInverse_splittingOfFunOnFintypeSurjective onto
  obtain ⟨n,B,inj,range⟩ := Lattice.basis L.ker
  let g := fun z : K ⊕ Fin n → ℤ => s (first z) + B (second z)
  have add (z w) : g (z+w) = g z + g w := by
    change s (first z + first w) + B (second z + second w) = _
    rw [map_add,map_add]
    unfold g
    abel
  obtain ⟨M,eq⟩ := of_add g add
  have e (z) : L (act M z) = first z := by
    have t : L (B (second z)) = 0 := (range _).mpr ⟨_,rfl⟩
    rw [eq,show g z = _ from rfl]
    exact (map_add L _ _).trans (by rw [inv _,t,add_zero])
  refine ⟨n,M,⟨?_,?_⟩,e⟩
  · intro x y h
    have a : first x = first y := by rw [← e,← e,h]
    rw [eq,eq] at h
    unfold g at h
    rw [a,add_right_inj] at h
    exact (rejoin x).symm.trans (by rw [a,inj h,rejoin])
  intro z
  have ker : z - s (L z) ∈ L.ker := by rw [LinearMap.mem_ker,map_sub,inv _,sub_self]
  obtain ⟨v,hv⟩ := (range _).mp ker
  refine ⟨Sum.elim (L z) v,?_⟩
  rw [eq]
  change s (L z) + B v = z
  rw [hv,add_sub_cancel]

theorem boxed {E : Set (K → ℤ)} (fin : E.Finite) :
    ∃ m : ℕ, ∀ x ∈ E, ∀ i, |x i| ≤ (m : ℤ) := by
  have h := (fin.prod (finite_univ (α := K))).image (fun t => |t.1 t.2|)
  obtain ⟨m,hm⟩ := bddAbove_def.mp h.bddAbove
  exact ⟨m.toNat,fun x hx i => (hm _ ⟨(x,i),⟨hx,trivial⟩,rfl⟩).trans (Int.self_le_toNat m)⟩

variable [DecidableEq I]

def Valid (q : Cost I) (k n : ℕ) (M : Columns (Fin k ⊕ Fin n) I) :=
  Function.Bijective (act M) ∧ Plain (q.after (route M)) ∧ ∃ L, Bound (q.after (route M)) L

theorem complete {Q : Guard I} (h : Q.Static) :
    ∃ k n M, Valid (compileGuard Q).num k n M := by
  let k := Module.finrank ℤ Q.image.range
  let e := (Module.finBasis ℤ Q.image.range).equivFun
  let L := e.toLinearMap.comp Q.image.rangeRestrict
  have onto : Function.Surjective L := by
    intro x
    obtain ⟨⟨y,z,hz⟩,rfl⟩ := e.surjective x
    exact ⟨z,congrArg e (Subtype.ext hz)⟩
  have iff (x y) : L x = L y ↔ Q.image x = Q.image y :=
    ⟨fun t => congrArg Subtype.val (e.injective t),fun t => congrArg e (Subtype.ext t)⟩
  obtain ⟨n,M,bij,proj⟩ := split L onto
  have fin : (L '' Q.region false).Finite := by
    let s := L.splittingOfFunOnFintypeSurjective onto
    have inv : Function.LeftInverse L s := L.leftInverse_splittingOfFunOnFintypeSurjective onto
    apply Set.Finite.of_injOn (f := fun v => Q.image (s v)) _ _ (h.finite false)
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨z,hz,(iff _ _).mp (inv _).symm⟩
    intro a _ b _ eq
    exact (inv a).symm.trans (((iff _ _).mpr eq).trans (inv b))
  obtain ⟨m,hm⟩ := boxed fin
  refine ⟨k,n,M,bij,?_,m,?_⟩
  · intro z
    let w : Fin k ⊕ Fin n → ℤ := Sum.elim (first z) 0
    have eq : Q.image (act M z) = Q.image (act M w) :=
      (iff _ _).mp (by rw [proj,proj]; rfl)
    change (compileGuard Q).num (act M z) = (compileGuard Q).num (act M w)
    rw [← Int.cast_inj (α := ℚ),compiled_num,compiled_num,h.same eq]
  intro i z hz
  have hz' : act M z ∈ Q.region false := by rw [← allowed_eq]; exact hz
  exact hm (first z) ⟨_,hz',proj z⟩ i

end Squares.One.Search.Cylinder
