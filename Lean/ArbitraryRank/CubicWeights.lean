import CubicNumberSpace

/-! Balance without a dimension count. The trace-like sum L has no
nonzero integral weight. Projection outside the support strictly enlarges
that support. Descending induction then proves simultaneous splitting
and balance, without assuming the projections commute. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open scoped Classical
variable {ι σ : Type} [Fintype σ] {A : σ → M ι} {L P : M ι} {x : V ι}

def support (A : σ → M ι) (x : V ι) : Finset σ := Finset.univ.filter fun i => A i x = x
def outside (A : σ → M ι) (x : V ι) : Finset σ := Finset.univ.filter fun i => A i x ≠ x

theorem in_support (A : σ → M ι) (x : V ι) (i : σ) :
    i ∈ support A x ↔ A i x = x := by simp [support]
theorem out_support (A : σ → M ι) (x : V ι) (i : σ) :
    i ∈ outside A x ↔ A i x ≠ x := by simp [outside]

def charge (A : σ → M ι) (x : V ι) : ℤ :=
  3 * (support A x).card - (Fintype.card σ : ℤ)

def Joint (P : M ι) (A : σ → M ι) (x : V ι) : Prop :=
  P x = x ∧ x ≠ 0 ∧ charge A x = 0 ∧ ∀ i, A i x = x ∨ A i x = 0

structure System (P L : M ι) (A : σ → M ι) : Prop where
  no_weight : ∀ ⦃n : ℤ⦄, n ≠ 0 → ∀ ⦃v⦄, L v = (n : K) • v → v = 0
  action : ∀ ⦃v⦄, P v = v → L v = (3 : K) • (∑ i, A i v) - (Fintype.card σ : K) • v
  into : ∀ i x, P (A i x) = A i x
  idem : ∀ i x, A i (A i x) = A i x
  stable : ∀ i j x, A i (A j (A i x)) = A j (A i x)

namespace System
variable (h : System P L A)
include h

theorem enlarge {i : σ} (hi : i ∈ outside A x) :
    (support A x).card < (support A (A i x)).card := by
  apply Finset.card_lt_card
  constructor
  · intro j hj
    have he := h.stable j i x
    rw [(in_support _ _ _).mp hj] at he
    exact (in_support _ _ _).mpr he
  intro he
  exact (out_support _ _ _).mp hi ((in_support _ _ _).mp
    (he ((in_support _ _ _).mpr (h.idem i x))))

theorem formula (hp : P x = x) :
    L x = (charge A x : K) • x + (3 : K) • ∑ i ∈ outside A x, A i x := by
  have hs : ∑ i ∈ support A x, A i x = ((support A x).card : K) • x := by
    rw [Finset.sum_congr (s₂ := support A x) (g := fun _ => x) rfl
      (fun i hi => (in_support _ _ _).mp hi),Finset.sum_const,Nat.cast_smul_eq_nsmul]
  have he : ∑ i, A i x = ∑ i ∈ support A x, A i x + ∑ i ∈ outside A x, A i x :=
    (Finset.sum_filter_add_sum_filter_not _ (fun i => A i x = x) (fun i => A i x)).symm
  rw [h.action hp,he,hs,smul_add,smul_smul,charge,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast,Int.cast_natCast,sub_smul]
  abel

theorem balance (hp : P x = x) (hx : x ≠ 0) :
    charge A x ≤ 0 ∧ L x = 0 ∧ x ∈ Submodule.span K {u | Joint P A u} := by
  suffices ∀ n, ∀ v, P v = v → v ≠ 0 → Fintype.card σ - (support A v).card = n →
      charge A v ≤ 0 ∧ L v = 0 ∧ v ∈ Submodule.span K {u | Joint P A u} from
    this _ x hp hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hv hn hm
    have hi (i) (he : i ∈ outside A v) (h0 : A i v ≠ 0) :
        charge A v < 0 ∧ L (A i v) = 0 ∧ A i v ∈ Submodule.span K {u | Joint P A u} := by
      have hlt := h.enlarge he
      have hb := (support A (A i v)).card_le_univ
      obtain ⟨h1,h2,h3⟩ := ih _ (show Fintype.card σ - (support A (A i v)).card < n by omega)
        _ (h.into i v) h0 rfl
      exact ⟨by unfold charge at *;omega,h2,h3⟩
    have he := h.formula hv
    by_cases hneg : charge A v < 0
    · have hw := hneg.ne
      let S := Submodule.span K {u | Joint P A u}
      let w := (3 : K) • ∑ i ∈ outside A v, A i v
      have hkeep (i) (hi' : i ∈ outside A v) : L (A i v) = 0 ∧ A i v ∈ S := by
        by_cases h0 : A i v = 0
        · rw [h0,map_zero];exact ⟨rfl,S.zero_mem⟩
        exact (hi i hi' h0).2
      have hl : L w = 0 := by
        unfold w
        rw [map_smul,map_sum,Finset.sum_eq_zero (fun i hi' => (hkeep i hi').1),
          smul_zero]
      have hs : w ∈ S :=
        S.smul_mem _ (Submodule.sum_mem _ fun i hi' => (hkeep i hi').2)
      change L v = (charge A v : K) • v + w at he
      have hlv : L v = 0 := h.no_weight hw (by
        calc
          L (L v) = L ((charge A v : K) • v + w) := congrArg L he
          _ = _ := by rw [map_add,map_smul,hl,add_zero])
      refine ⟨hneg.le,hlv,?_⟩
      rw [hlv] at he
      exact (S.smul_mem_iff (Int.cast_ne_zero.mpr hw : (charge A v : K) ≠ 0)).mp
        ((eq_neg_of_add_eq_zero_left he.symm).symm ▸ S.neg_mem hs)
    have hz (i) (hi' : i ∈ outside A v) : A i v = 0 := by
      by_contra h0
      exact hneg (hi i hi' h0).1
    rw [Finset.sum_eq_zero hz,smul_zero,add_zero] at he
    have hq : charge A v = 0 := by
      by_contra hne
      exact hn (h.no_weight hne he)
    refine ⟨hq.le,by rw [he,hq,Int.cast_zero,zero_smul],Submodule.subset_span ?_⟩
    refine ⟨hv,hn,hq,fun i => or_iff_not_imp_left.mpr ?_⟩
    exact fun he' => hz i ((out_support _ _ _).mpr he')

end System
#print axioms System.balance
end CubicMin.Galois
