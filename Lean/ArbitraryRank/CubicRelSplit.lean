import CubicRelStates

/-! A common bound for generators of the multiplicative kernel and for inhomogeneous witnesses. The proof constructs no unit basis. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois



variable {ι κ : Type} [Fintype ι] [Fintype κ] {D d R : ℕ} {x : κ → ι → ℝ*} {z : ι → ℤ} {f : ℕ → ℤ}

def Kernel (x : κ → ι → ℝ*) (z : ι → ℤ) := ∀ j, word (x j) z = 1

def limit (D d n m : ℕ) (f : ℕ → ℤ) := (width D d n f)^m

theorem data (h : ∀ j i, Alg (x j i)) :
    ∃ D d : ℕ, 0 < D ∧ ∃ f : ℕ → ℤ, ∀ j i, Equation D d f (x j i) := by
  choose v hv using fun j i => exists_right (h j i)
  obtain ⟨D,d,hD,f,hf⟩ := common (fun p : κ × ι => v p.1 p.2)
  exact ⟨D,d,hD,f,fun j i => (relate_equation (hv j i)).mpr (hf (j,i))⟩

theorem split (hD : 0 < D) (hx : ∀ j i, 0 < x j i)
    (hc : ∀ j i, Alg (x j i)) (he : ∀ j i, Equation D d f (x j i))
    (hR : limit D d (Fintype.card ι) (Fintype.card κ) f < R) (hz : Kernel x z)
    (hi : Inside R z) :
    ∃ s < R, ∃ t < R, ∃ u v, z = u+v ∧ Kernel x u ∧ Kernel x v ∧ Inside s u ∧ Inside t v ∧
      ∀ i, 0 ≤ z i → 0 ≤ u i ∧ 0 ≤ v i := by
  have hpos : 0 < R := Nat.zero_lt_of_lt hR
  choose p hp using fun j => labels hD (hx j) (hc j) (he j) hpos (hz j)
  let b := limit D d (Fintype.card ι) (Fintype.card κ) f
  have hb : b < R := hR
  let q (k : Fin (b+1)) (j : κ) := p j k.val
  obtain ⟨k,l,hkl,hq⟩ := Fintype.exists_ne_map_eq_of_card_lt q (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self b)
  obtain ⟨k,l,hlt,hq⟩ : ∃ k l : Fin (b+1), k.val < l.val ∧ q k = q l := by
    rcases lt_or_gt_of_ne hkl with hk|hk
    · exact ⟨k,l,hk,hq⟩
    · exact ⟨l,k,hk,hq.symm⟩
  have hl := l.isLt
  let u := walk R z l - walk R z k
  have hu : Kernel x u := fun j => hp j _ _ (congrFun hq j)
  have hv : Kernel x (z-u) := fun j => word_sub (fun i => (hx j i).ne') _ _
    ((hz j).trans (hu j).symm)
  have hdist := split_dist hpos hi hlt.le (by omega)
  exact ⟨l.val-k.val,by omega,R-(l.val-k.val),by omega,
    u,z-u,by abel,hu,hv,hdist.1,hdist.2,
    fun _ hs => binary hpos hlt.le (by omega) hs⟩

#print axioms data
#print axioms split
end CubicMin.Machine.Relation
