import CubicShort

/-! Choose the longitudinal projection by dual coordinates. The
transverse projection needs only the joint kernel of the top rows.
It respects the marked affine chart even when the center is nonzero. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ σ : Type} {f : Marked ι} {T : ℝ*} {x y z : Space ι}

theorem transverse [Fintype ι] [Fintype κ] {A : Op ι} {L : MapV ι κ}
    (ht : StdL f.time) (ha : StdMap A) (hl : StdMap L)
    (haa : ∀ x, A (A x) = A x)
    (hta : ∀ x, f.time (A x) = 0) (hla : ∀ x, L (A x) = 0)
    (hc : StdV z) (h1 : f.time z = 1) (h0 : L z = 0) :
    ∃ d : Split ι, d.Real ∧ d.A = A ∧ (∀ x, f.time (d.Y x) = 0) ∧
      (∀ x, L (d.Y x) = L x) ∧ ∀ x, L x = 0 → d.Y x = 0 := by
  obtain ⟨Q,hQ,hq⟩ := hl.section_exists
  let R := (LinearMap.id : Op ι) - A
  let U := (LinearMap.id : Op ι) - f.time.smulRight z
  let Y := ((R.comp U).comp Q).comp L
  have hY (x) : Y x = R (U (Q (L x))) := rfl
  have hz (x) : L x = 0 → Y x = 0 := fun he => by simp [hY,he]
  have hy (x) : L (Y x) = L x := by
    rw [hY]
    simp [R,U,hla,h0,hq]
  have hi (x) : Y (Y x) = Y x := by rw [hY (Y x),hy,← hY]
  have he (x) : A (Y x) = 0 := by simp [hY,R,haa]
  have hs : StdMap U := fun _ hx => hx.sub (hc.smul (ht hx))
  refine ⟨⟨A,Y,haa,hi,he,fun x => hz _ (hla x)⟩,
    ⟨ha,(((StdMap.id.sub ha).comp hs).comp hQ).comp hl⟩,rfl,?_,hy,hz⟩
  intro x
  change f.time (Y x) = _
  simp [hY,R,U,hta,h1]

namespace Pencil
open scoped Classical
variable [Fintype σ] {p : Pencil f σ T}

def leading (p : Pencil f σ T) (b : Duals p.dir) : Op ι :=
  ∑ i ∈ Finset.univ.filter p.Top, ((coord i).comp b.read).smulRight (p.dir i)

theorem leading_apply (b : Duals p.dir) (x : Space ι) :
    p.leading b x = ∑ i ∈ Finset.univ.filter p.Top, b.read x i • p.dir i := by
  simp only [leading,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,coord_apply]

theorem leading_dir (b : Duals p.dir) (i : σ) :
    p.leading b (p.dir i) = if p.Top i then p.dir i else 0 := by
  simp [leading_apply,b.dual,unitV_eq,ite_smul]

theorem leading_idem (b : Duals p.dir) (x : Space ι) :
    p.leading b (p.leading b x) = p.leading b x := by
  rw [leading_apply b x,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul,leading_dir,ite_eq_left (Finset.mem_filter.mp hi).2]

theorem leading_silent (b : Duals p.dir) (x : Space ι) : p.Silent (p.leading b x) := by
  intro i y
  simp [leading_apply,map_sum,LinearMap.sum_apply,p.orth]

theorem leading_time (b : Duals p.dir) (ht : ∀ i, f.time (p.dir i) = 0) (x : Space ι) :
    f.time (p.leading b x) = 0 := by
  simp [leading_apply,map_sum,ht]

variable [Fintype ι]

def sensor (p : Pencil f σ T) : MapV ι ({i // p.Top i} × ι) :=
  LinearMap.pi fun ij => f.B (p.dir ij.1) (unitV ij.2)

omit [Fintype σ] in
theorem sensor_zero (p : Pencil f σ T) (x : Space ι) :
    p.sensor x = 0 ↔ ∀ i, p.Top i → f.B (p.dir i) x x = 0 := by
  constructor
  · intro he i hi
    apply Marked.rows_zero (x := x)
    exact funext fun j => congrFun he (⟨i,hi⟩,j)
  · intro he
    funext ⟨⟨i,hi⟩,j⟩
    change f.B (p.dir i) (unitV j) x = 0
    rw [f.swap']
    exact (p.semidef i).kernel (he i hi) _

omit [Fintype σ] in
theorem sensor_eq (h : p.sensor x = p.sensor y) (i) (hi : p.Top i) (z : Space ι) :
    f.B (p.dir i) x z = f.B (p.dir i) y z :=
  Marked.rows_eq (funext fun j => congrFun h (⟨i,hi⟩,j)) z

theorem adapted_exists (b : Duals p.dir) (hf : f.Real)
    (ht : ∀ i, f.time (p.dir i) = 0)
    (hc : StdV z) (h1 : f.time z = 1) (h0 : ∀ i, f.B (p.dir i) z z = 0) :
    ∃ d, p.Adapted d ∧ d.A = p.leading b := by
  have ha : StdMap (p.leading b) := by
    intro x hx
    rw [leading_apply]
    exact StdV.sum fun i _ => (p.std i).smul (b.coeff.std hx i)
  have hs : StdMap p.sensor := fun _ hx ij => hf.2 (p.std _) (unitV_std ij.2) hx
  have hz (x) : p.sensor (p.leading b x) = 0 :=
    (p.sensor_zero _).mpr fun i _ => leading_silent b x i _
  obtain ⟨d,hd,he,hy,hl,hz'⟩ := transverse hf.1 ha hs (leading_idem b) (leading_time b ht)
    hz hc h1 ((p.sensor_zero z).mpr fun i _ => h0 i)
  refine ⟨d,⟨hd,⟨by rw [he];exact leading_time b ht,hy,?_⟩,by rw [he];exact leading_silent b,
    ?_,?_,fun x hx => hz' x ((p.sensor_zero x).mpr hx)⟩,he⟩
  · intro x y w
    simp only [he,leading_apply,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    rw [sensor_eq (hl y) i hh,f.swap' (p.dir i) y (d.Y w),sensor_eq (hl w) i hh,f.swap']
  · intro i hi
    rw [he,leading_dir,ite_eq_left hi]
  · intro i hi
    rw [he,leading_dir,ite_eq_right (fun h => h hi)]

end Pencil
#print axioms Pencil.adapted_exists
end CubicMin
