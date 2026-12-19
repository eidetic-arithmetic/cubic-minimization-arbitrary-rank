import CubicRealSlot
import CubicNormalized

/-! Integral actions will be obtained by dressing a Galois-equivariant
array of scalars with the three projections in each block. We first
supply the whole finite array of projections, including all conjugates,
directly from a rational tensor and its interior direction. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open scoped Classical
variable {ι β : Type} {f : Marked ι} {F : Tensor ι} {u : Space ι}

/-- The first slot is the unique real slot. The stabilizer of a block
acts transitively on its three slots. -/
structure Layout (ι β : Type) where
  part : β → M ι
  slot : β → Fin 3 → M ι
  distinct : Function.Injective part
  separate : ∀ i, Function.Injective (slot i)
  fixed : ∀ i, twist cc (part i) = part i
  real : ∀ i j, twist cc (slot i j) = slot i j ↔ j = 0
  transit : ∀ i j, ∃ g, twist g (part i) = part i ∧ twist g (slot i 0) = slot i j
  stable : ∀ g i, ∃ k, twist g (part i) = part k ∧
    ∀ j, ∃ l, twist g (slot i j) = slot k l
  sum : ∀ i v, ∑ j, slot i j v = part i v
  orth : ∀ i ⦃j k⦄, j ≠ k → ∀ v, slot i j (slot i k v) = 0

/-- The eventual complete cover is constructed by primitive refinement.
Array validation itself needs only the finite grading identities. -/
structure Assigned [Fintype ι] (L : Layout ι β) (F : Tensor ι) (c : Cover f β) : Prop where
  ext : Extension f F
  grade : ∀ i j, F.Grade (L.part i) (L.slot i j)
  part : ∀ i, Bridge (c.d i).block (L.part i)
  lead : ∀ i, Bridge (c.d i).A (L.slot i 0)

variable [Fintype ι]

theorem Tensor.RealGrade.stable (he : Extension f F) (hu : f.Axis u)
    {P A S B : M ι} (h : F.RealGrade P A) (hb : F.RealGrade S B) (g : G)
    (hg : twist g P = S) (i : Fiber P A P) :
    ∃ j : Fiber S B S, twist g (Fiber.proj i) = Fiber.proj j := by
  obtain ⟨k,hk,ha⟩ := Fiber.repr i
  obtain ⟨r,hr,hr'⟩ := h.translate he hu hb g hg
  have hp : twist (g*k*r⁻¹) S = S := by
    rw [twist_mul,show twist r⁻¹ S = P by rw [← hr,twist_inv],twist_mul,hk,hg]
  refine ⟨Fiber.ofTwist B (g*k*r⁻¹) hp,?_⟩
  change _ = twist (g*k*r⁻¹) B
  rw [twist_mul,← hr',twist_inv,twist_mul,ha]

theorem Extension.layout (he : Extension f F) (hu : f.Axis u) :
    ∃ n, ∃ L : Layout ι (Fin n), ∃ c : Cover f (Fin n), c.Full ∧ Assigned L F c := by
  have hf := he.faithful hu.faithful
  let I := {P : M ι // F.Good P}
  let : Fintype I := (Tensor.Good.finite hf).fintype
  let n := Fintype.card I
  let z : Fin n ≃ I := (Fintype.equivFin I).symm
  let p := fun i => (z i).val
  have hp : Function.Injective p := fun _ _ h => z.injective (Subtype.ext h)
  have hall (Q) (hQ : F.Good Q) : ∃ i, p i = Q :=
    ⟨z.symm ⟨Q,hQ⟩,congrArg Subtype.val (z.apply_symm_apply _)⟩
  have good (i) : F.Good (p i) := (z i).property
  choose A ha using show ∀ i, ∃ A, F.RealGrade (p i) A from good
  choose d hd hs hb ht using fun i => (ha i).descend he ((ha i).part.real he hu) (ha i).real
  have hn (i) : (d i).block ≠ 0 := fun hh => (ha i).atom.nonzero (((hb i).iff Bridge.zero).mp hh)
  have ho : ∀ ⦃i j⦄, i ≠ j → ∀ x, (d i).block ((d j).block x) = 0 := by
    intro i j hij x
    have h := (ha i).atom.orthogonal (ha j).atom hf (fun heq => hij (hp heq))
    exact DFunLike.congr_fun ((((hb i).comp (hb j)).iff Bridge.zero).mpr (LinearMap.ext h)) x
  let c : Cover f (Fin n) := ⟨d,hd,hs,hn,ho⟩
  have hfull : c.Full := by
    intro s hal hsep hne
    obtain ⟨P,B,hP,Q,hQ,hpq⟩ := he.refine hu hsep hal hne
    obtain ⟨i,hi⟩ := hall P ⟨B,hP⟩
    rw [← hi] at hpq
    exact ⟨i,fun x => DFunLike.congr_fun (((hQ.comp (hb i)).iff (hb i)).mpr
      (LinearMap.ext hpq)) x⟩
  have horder (i) : ∃ e : Fin 3 ≃ Fiber (p i) (A i) (p i),
      e 0 = Fiber.start (p i) (A i) := by
    have : Nonempty (Fiber (p i) (A i) (p i)) := ⟨Fiber.start _ _⟩
    exact order_three (Fiber.three (ha i) he hu) _
  choose e he' using horder
  let a := fun i j => Fiber.proj (e i j)
  have a0 (i) : a i 0 = A i := by unfold a;rw [he'];rfl
  have hinj (i) : Function.Injective (a i) :=
    fun _ _ h => (e i).injective (Fiber.ext h)
  have hg (i j) : F.Grade (p i) (a i j) := Fiber.grade (e i j) (ha i).toGrade
  have hr (i j) : twist cc (a i j) = a i j ↔ j = 0 := by
    constructor
    · intro hh
      exact hinj i (((ha i).unique he hu (hg i j) hh).symm.trans (a0 i).symm)
    rintro rfl;rw [a0,(ha i).real]
  have htr (i j) : ∃ g, twist g (p i) = p i ∧ twist g (a i 0) = a i j := by
    rw [a0];exact Fiber.repr (e i j)
  have hst (g i) : ∃ k, twist g (p i) = p k ∧ ∀ j, ∃ l, twist g (a i j) = a k l := by
    obtain ⟨k,hk⟩ := hall _ ((good i).conjugate he hu g)
    refine ⟨k,hk.symm,fun j => ?_⟩
    obtain ⟨m,hm⟩ := (ha i).stable he hu (ha k) g hk.symm (e i j)
    exact ⟨(e k).symm m,hm.trans (congrArg Fiber.proj ((e k).apply_symm_apply _).symm)⟩
  have hsum (i v) : ∑ j, a i j v = p i v := by
    have : Nonempty (Fiber (p i) (A i) (p i)) := ⟨Fiber.start _ _⟩
    exact ((e i).sum_comp (fun j => Fiber.proj j v)).trans (Fiber.sum (ha i) he hu v)
  let L : Layout ι (Fin n) := ⟨p,a,hp,hinj,fun i => (hb i).real,hr,htr,hst,hsum,
    fun i _ _ hij => Fiber.orthogonal (ha i) he hu (fun heq => hij ((e i).injective heq))⟩
  exact ⟨n,L,c,hfull,he,hg,hb,fun i =>
    by change Bridge (d i).A (a i 0);rw [a0];exact ht i⟩

#print axioms Extension.layout
end CubicMin.Galois
