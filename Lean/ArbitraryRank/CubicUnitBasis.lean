import CubicRoundLogs

/-! A finite basis of paired integral transformations with a
nonsingular real logarithm matrix gives the covering property required
by the sieve. All words and their inverses use the same finite set. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Cover
open scoped Classical
variable {ι β : Type} [Fintype β] {f : Marked ι} {c : Cover f β}
  {v w : β → ℝ} {s : Finset (Op ι)} {g h : Op ι}

structure Step (c : Cover f β) (v : β → ℝ) (g : Op ι) : Prop where
  lattice : ZMap g
  alg : AlgV (expV v)
  action : c.Action g (expV v)

theorem Step.good (hg : c.Step v g) : c.UnitAction g := ⟨hg.lattice,_,hg.alg,hg.action⟩

structure Pair (c : Cover f β) (v : β → ℝ) (g h : Op ι) : Prop where
  pos : c.Step v g
  neg : c.Step (-v) h
  left : ∀ x, h (g x) = x
  right : ∀ x, g (h x) = x

def HasWord (c : Cover f β) (s : Finset (Op ι)) (v : β → ℝ) : Prop :=
  ∃ g h, Generated s g ∧ Generated s h ∧ (∀ x, h (g x) = x) ∧ c.Action g (expV v)

namespace HasWord

theorem zero : c.HasWord s 0 :=
  ⟨_,_,Generated.id,Generated.id,fun _ => rfl,by rw [expV_zero];exact Action.id⟩

theorem add (hv : c.HasWord s v) (hw : c.HasWord s w) : c.HasWord s (v+w) := by
  obtain ⟨a,b,ha,hb,hi,hv⟩ := hv
  obtain ⟨d,e,hd,he,hj,hw⟩ := hw
  exact ⟨_,_,ha.comp hd,he.comp hb,fun x => by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hi,hj],expV_add v w ▸ hv.comp hw⟩

theorem nat (hv : c.HasWord s v) (m : ℕ) : c.HasWord s (m • v) := by
  induction m with
  | zero => rw [zero_smul];exact zero
  | succ n ih => rw [succ_nsmul];exact ih.add hv

theorem int (hv : c.HasWord s v) (hn : c.HasWord s (-v)) (m : ℤ) :
    c.HasWord s (m • v) := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast,natCast_zsmul];exact hv.nat _
  | negSucc n => rw [Int.negSucc_eq,neg_smul,← Nat.cast_succ,natCast_zsmul,← smul_neg];exact hn.nat _

end HasWord

structure UnitBasis (c : Cover f β) where
  M : β → β → ℝ
  onto : Function.Surjective (logMap M)
  pos : β → Op ι
  neg : β → Op ι
  pairs : ∀ i, c.Pair (fun k => M k i) (pos i) (neg i)

namespace UnitBasis
variable (a : c.UnitBasis)

def gen : Finset (Op ι) := Finset.univ.image a.pos ∪ Finset.univ.image a.neg

theorem ok (g) (hg : g ∈ a.gen) : c.UnitAction g := by
  rcases Finset.mem_union.mp hg with h|h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (a.pairs i).pos.good
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (a.pairs i).neg.good

theorem word (z : β → ℤ) : c.HasWord a.gen (logMap a.M (fun i => ↑(z i))) := by
  have he : logMap a.M (fun i => ↑(z i)) = ∑ i, z i • (fun k => a.M k i) := by
    funext k
    rw [logMap_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,zsmul_eq_mul,mul_comm]
  rw [he]
  refine Finset.sum_induction _ _ (fun _ _ => HasWord.add) HasWord.zero (fun i _ => ?_)
  have hp : Generated a.gen (a.pos i) :=
    Generated.single (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hn : Generated a.gen (a.neg i) :=
    Generated.single (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact HasWord.int ⟨_,_,hp,hn,(a.pairs i).left,(a.pairs i).pos.action⟩
    ⟨_,_,hn,hp,(a.pairs i).right,(a.pairs i).neg.action⟩ _

def group : c.Group where
  gen := a.gen
  ok := a.ok
  C := (log_cover a.onto).choose
  cover := by
    intro r hr hp
    obtain ⟨z,hz⟩ := (log_cover a.onto).choose_spec hr hp
    obtain ⟨g,h,hg,hh,hi,ha⟩ := a.word z
    exact ⟨g,h,_,hg,hh,hi,expV_std _,ha,hz⟩

end UnitBasis
#print axioms UnitBasis.group
end CubicMin.Cover
