import CubicFieldTensor

/-! Positivity at the chosen real embedding controls all complex
summands. The polar test only needs the real axis, which need not have
algebraic coordinates. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι : Type} {F : Tensor ι} {f : Marked ι} {u x y : Space ι}
  {v w z p q : V ι}

namespace Tensor
def Faithful (F : Tensor ι) : Prop :=
  ∀ ⦃v⦄, F.time v = 0 → (∀ x y, F.B v x y = 0) → v = 0

def HermitianNull (F : Tensor ι) (v : V ι) : Prop :=
  F.time v = 0 ∧ ∀ z, F.B v (act cc v) z = 0

theorem hermitian (F : Tensor ι) (hp : act cc p = p) (hq : act cc q = q) (z) :
    F.B (p + ii • q) (act cc (p + ii • q)) z = F.B p p z + F.B q q z := by
  rw [act_add,act_smul,hp,hq,cc_ii]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,F.swap q p]
  linear_combination -(F.B q q z) * ii_sq

theorem sides {x y : Space ι} (h : Extension f F)
    (hp : Link x p) (hq : Link y q) (ht : F.time (p + ii • q) = 0) :
    f.time x = 0 ∧ f.time y = 0 := by
  rw [map_add,map_smul,smul_eq_mul] at ht
  exact cancellation (h.time hp) (h.time hq) ht

end Tensor

namespace Extension
variable [Fintype ι]

theorem faithful (h : Extension f F) (hf : f.Faithful) : F.Faithful := by
  intro v ht hb
  obtain ⟨x,y,p,q,hp,hq,rfl⟩ := vector_parts v
  obtain ⟨h1,h2⟩ := Tensor.sides h hp hq ht
  have he (i j) : f.B x (unitV i) (unitV j) = 0 ∧ f.B y (unitV i) (unitV j) = 0 := by
    apply cancellation (h.form hp (Link.unit i) (Link.unit j)) (h.form hq (Link.unit i) (Link.unit j))
    simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      using hb (e i) (e j)
  have hx : x = 0 := by
    apply hf h1;intro a b
    rw [← unitV_sum a,← unitV_sum b]
    simp [map_sum,LinearMap.sum_apply,fun i j => (he i j).1]
  have hy : y = 0 := by
    apply hf h2;intro a b
    rw [← unitV_sum a,← unitV_sum b]
    simp [map_sum,LinearMap.sum_apply,fun i j => (he i j).2]
  rw [hp.zero_iff.mp hx,hq.zero_iff.mp hy,smul_zero,add_zero]

theorem null_parts (h : Extension f F) (hu : f.Axis u) (hv : F.HermitianNull v) :
    ∃ x y p q, Link x p ∧ Link y q ∧ v = p + ii • q ∧ f.Null u x ∧ f.Null u y := by
  obtain ⟨x,y,p,q,hp,hq,rfl⟩ := vector_parts v
  obtain ⟨h1,h2⟩ := Tensor.sides h hp hq hv.1
  have he (i) : f.B x x (unitV i) + f.B y y (unitV i) = 0 := by
    apply ((h.form hp hp (Link.unit i)).add (h.form hq hq (Link.unit i))).zero_iff.mpr
    rw [← F.hermitian hp.real hq.real,hv.2]
  have hz : f.B u x x + f.B u y y = 0 := by
    rw [f.swap u x,f.swap' x u,f.swap u y,f.swap' y u,← unitV_sum u,map_sum,map_sum,
      ← Finset.sum_add_distrib]
    simp only [map_smul,← smul_add,he,smul_zero,Finset.sum_const_zero]
  exact ⟨x,y,p,q,hp,hq,rfl,⟨h1,by linarith only [hz,hu.psd x,hu.psd y]⟩,
    h2,by linarith only [hz,hu.psd x,hu.psd y]⟩

theorem orth (h : Extension f F) (hu : f.Axis u)
    (hp : Link x p) (hq : Link y q) (hx : f.Null u x) (hy : f.Null u y)
    (hz : F.time z = 0) : F.B p q z = 0 := by
  obtain ⟨a,b,r,s,hr,hs,rfl⟩ := vector_parts z
  obtain ⟨h1,h2⟩ := Tensor.sides h hr hs hz
  rw [map_add,map_smul,(h.form hp hq hr).zero_iff.mp (hu.cross hx hy h1),
    (h.form hp hq hs).zero_iff.mp (hu.cross hx hy h2),smul_zero,add_zero]

theorem cross (h : Extension f F) (hu : f.Axis u)
    (hv : F.HermitianNull v) (hw : F.HermitianNull w) (hz : F.time z = 0) :
    F.B v w z = 0 := by
  obtain ⟨x,y,p,q,hp,hq,rfl,hx,hy⟩ := h.null_parts hu hv
  obtain ⟨a,b,r,s,hr,hs,rfl,ha,hb⟩ := h.null_parts hu hw
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    h.orth hu hp hr hx ha hz,h.orth hu hp hs hx hb hz,
    h.orth hu hq hr hy ha hz,h.orth hu hq hs hy hb hz,smul_zero,add_zero]

end Extension
#print axioms Extension.cross
end CubicMin.Galois
