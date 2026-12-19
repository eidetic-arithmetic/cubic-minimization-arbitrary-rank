import CubicCongruence

/-! A finite coefficient field for the entire layout. Each embedding
of this field acts on all its blocks and slots, independently of the
choice of extension to an automorphism of the algebraic closure. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois

abbrev Emb (D : Type) [Field D] [Algebra ℚ D] := D →ₐ[ℚ] K

def post {D : Type} [Field D] [Algebra ℚ D] (g : G) : Equiv.Perm (Emb D) where
  toFun σ := g.toAlgHom.comp σ
  invFun σ := g.symm.toAlgHom.comp σ
  left_inv σ := AlgHom.ext fun x => g.symm_apply_apply (σ x)
  right_inv σ := AlgHom.ext fun x => g.apply_symm_apply (σ x)

theorem post_apply {D : Type} [Field D] [Algebra ℚ D] (g : G) (σ : Emb D) (x : D) :
    post g σ x = g (σ x) := rfl

variable {D : IntermediateField ℚ K} {ι β : Type} {L : Layout ι β}

def liftEmb (σ : Emb D) : G :=
  AlgEquiv.ofBijective (σ.liftNormal K) (AlgHom.normal_bijective ℚ K K _)

theorem liftEmb_apply (σ : Emb D) (x : D) : liftEmb σ (D.val x) = σ x :=
  AlgHom.liftNormal_commutes σ K x

namespace Layout
def Over (L : Layout ι β) (D : IntermediateField ℚ K) : Prop :=
  ∀ i j a b, L.slot i j (e a) b ∈ D

theorem field [Fintype ι] [Fintype β] (L : Layout ι β) :
    ∃ D : IntermediateField ℚ K, FiniteDimensional ℚ D ∧ L.Over D := by
  let entry := fun x : β × Fin 3 × ι × ι => L.slot x.1 x.2.1 (e x.2.2.1) x.2.2.2
  let s := Set.range entry
  have : Finite s := Set.finite_range entry
  refine ⟨IntermediateField.adjoin ℚ s,IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral),?_⟩
  exact fun i j a b => IntermediateField.subset_adjoin ℚ s ⟨(i,j,a,b),rfl⟩

namespace Over
variable [Fintype ι] (h : L.Over D)
include h

omit [Fintype ι] in
theorem part (i a b) : L.part i (e a) b ∈ D := by
  rw [← L.sum,Finset.sum_apply]
  exact D.sum_mem fun j _ => h i j a b

omit h in
theorem agree (P : M ι) (hp : ∀ a b, P (e a) b ∈ D)
    {σ : Emb D} {g : G} (hg : ∀ x : D, g (D.val x) = σ x) :
    twist (liftEmb σ) P = twist g P := by
  apply ext_e
  intro a
  funext b
  rw [twist_apply,twist_apply,act_e,act_e,act_apply,act_apply]
  exact (liftEmb_apply σ ⟨_,hp a b⟩).trans (hg _).symm

theorem post_slot (g : G) (σ : Emb D) (i j) :
    twist (liftEmb (post g σ)) (L.slot i j) = twist g (twist (liftEmb σ) (L.slot i j)) := by
  rw [← twist_mul]
  exact agree _ (h i j) fun x => congrArg g (liftEmb_apply σ x)

theorem post_part (g : G) (σ : Emb D) (i) :
    twist (liftEmb (post g σ)) (L.part i) = twist g (twist (liftEmb σ) (L.part i)) := by
  rw [← twist_mul]
  exact agree _ (h.part i) fun x => congrArg g (liftEmb_apply σ x)

theorem restrict_slot (g : G) (i j) :
    twist (liftEmb (post g D.val)) (L.slot i j) = twist g (L.slot i j) :=
  agree _ (h i j) fun _ => rfl

theorem restrict_part (g : G) (i) :
    twist (liftEmb (post g D.val)) (L.part i) = twist g (L.part i) :=
  agree _ (h.part i) fun _ => rfl

end Over
end Layout
#print axioms Layout.field
#print axioms Layout.Over.post_slot
end CubicMin.Galois
