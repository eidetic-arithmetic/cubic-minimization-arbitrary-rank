import CubicFrameLift
import CubicListing

/-! The external frame statement can be used in its ordinary
inhomogeneous form on integer points. We give the precise
specialization and construct the tables needed by the sieve. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι : Type} [Fintype ι]

theorem alg_rows : ∃ row : ℕ → Form ι, (∀ i, AlgL (row i)) ∧
    ∀ l, AlgL l → ∃ i, row i = l := by
  let : Countable Galois.K := Galois.numbers_countable
  let R := {l : Form ι // AlgL l}
  let v : R → ι → Galois.K := fun l j =>
    (Galois.exists_right (l.property (unitV_alg j))).choose
  have he (l : R) (j) : Galois.Rel (l.val (unitV j)) (v l j) :=
    (Galois.exists_right (l.property (unitV_alg j))).choose_spec
  have hi : Function.Injective v := by
    intro a b h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rw [← unitV_sum x,map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,map_smul]
    exact congrArg (x j • ·) (((he a j).iff (he b j)).mpr (congrFun h j))
  have : Countable R := hi.countable
  have : Nonempty R := ⟨0,fun _ _ => Alg.zero⟩
  obtain ⟨p,hp⟩ := exists_surjective_nat R
  refine ⟨fun i => (p i).val,fun i => (p i).property,fun l hl => ?_⟩
  obtain ⟨i,hi⟩ := hp ⟨l,hl⟩
  exact ⟨i,congrArg Subtype.val hi⟩

/-- The special case of (F) with epsilon = 1/(2r+2), raised to
the power 2r+2 and with height 2 plus the coordinate one-norm.
The rows are the homogenizations of real algebraic affine forms.
The conclusion concerns only independent spatial columns. -/
def AffineFrame : Prop :=
  ∀ (k r : ℕ) (l : Fin (r+1) → Form (Index k)), (∀ i, AlgL (l i)) →
  ∃ (E : Finset (Form (Index k))) (A : ℕ), 1 ≤ A ∧
    (∀ a ∈ E, RatL a ∧ a ≠ 0) ∧
    ∀ x : Space (Fin k), ZedV x → (∀ a ∈ E, a (aff x) ≠ 0) →
    ∃ P : Op (Fin k), ZMap P ∧ Function.Injective P ∧
      ∀ i j, |l i (hor (P (unitV j)))| ^ ((r+1)*2) ≤
        A * gauge (aff x) * |l i (aff x)| ^ ((r+1)*2)

theorem AffineFrame.book (F : AffineFrame) (k) :
    ∃ D : FrameBook (Index k), D.Lattice (fun x => x none = 1) := by
  obtain ⟨l,hl,ha⟩ := alg_rows (ι := Index k)
  choose E A hA hE he using fun r => F k r (fun i => l i.val) (fun i => hl i.val)
  let D : FrameBook (Index k) := ⟨l,hl,fun {_} => ha _,E,hE,A⟩
  refine ⟨D,?_⟩
  intro r v ht hv hc
  have hx : v = aff (spatial v) := by
    conv => lhs;rw [← pack_spatial v,ht]
    rfl
  obtain ⟨P,hp,hi,hs⟩ := he r (spatial v) (fun i => hv (some i))
    (fun a h => by rw [← hx];exact hc a h)
  let X := mat (FrameLift.augment (spatial v) P)
  refine ⟨X,FrameLift.lattice (fun i => hv (some i)) hp,?_,?_⟩
  · unfold X
    rw [lin_mat]
    exact FrameLift.injective _ hi
  · intro i hi j
    have hh := FrameLift.lift (l := l i) (hA r) (hs ⟨i,Nat.lt_succ_of_le hi⟩) j
    rw [← hx] at hh
    exact hh

theorem AffineFrame.atlas (F : AffineFrame) : ∃ D : FrameAtlas, D.Lattice := by
  choose D h using F.book
  exact ⟨D,h⟩

#print axioms AffineFrame.atlas
end CubicMin
