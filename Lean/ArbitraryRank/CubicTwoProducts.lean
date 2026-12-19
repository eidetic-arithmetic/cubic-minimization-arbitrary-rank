import CubicRowIsomorphism
import CubicPolynomialHeight

/-! The only Diophantine statement needed now is the ordinary real
Subspace Theorem. Apply it once to each side of a pairing on the same
rational quotient. Denominators occur only on the primal side. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot

def ProductSchmidt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {T : ℝ*} {z : Space ι} {P : MapV ι κ},
    Huge T → Generic z → HIntV z → ModerateV T z → AlgMap P → Function.Bijective P →
      ¬Small T (∏ i, P z i)

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {x : Space ι}
  {y : Form ι} {Q : MapV ι κ} {E : MapV κ ι} {l : τ → Form ι} {a : Space τ}

theorem denominator (hq : RatMap Q) (hz : HIntV x) :
    ∃ s, 0 < s ∧ Zed s ∧ HIntV (s • Q x) := by
  have hr : RatV (fun ij : κ × ι => Q (unitV ij.2) ij.1) :=
    fun ij => hq (unitV_zed ij.2).rat ij.1
  obtain ⟨s,hs,hz',hh⟩ := hr.clear
  have hi (i : κ) : IntL (s • (coord i).comp Q) := fun j => hh (i,j)
  exact ⟨s,hs,hz',fun i => (hi i).hint hz⟩

theorem projected (H : ProductSchmidt) (hd : Huge (gauge x)) (hq : RatMap Q)
    (hg : Generic (Q x)) (hz : HIntV x) {P : MapV κ τ} (hp : AlgMap P)
    (hi : Function.Bijective P) : ¬Small (gauge x) (∏ i, P (Q x) i) := by
  obtain ⟨s,hs,hz',hh⟩ := denominator hq hz
  have he : Generic (s • Q x) := by
    intro f hf hv
    rw [map_smul,smul_eq_mul] at hv
    exact hg hf ((mul_eq_zero.mp hv).resolve_left hs.ne')
  have hm := Moderate.map hd (Moderate.id x) hq.alg.std
  have h' : ModerateV (gauge x) (s • Q x) := fun i =>
    (Moderate.lim hd hz'.std.lim).mul (hm i)
  intro hu
  apply H hd he hh h' hp hi
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const]
  exact (hd.slow (hz'.std.lim.pow _)).mul_small hu

theorem Reduced.cost (h : Reduced x y l a) (hd : Huge (gauge x)) {w : Space τ}
    (hw : ∀ i, w i = l i x) (hm : ModerateV (gauge x) w)
    (hn : ¬Small (gauge x) (∏ i, w i)) : ModerateV (gauge x) a := by
  intro i
  have hi := (not_small_iff hd).mp hn
  have he := (Finset.prod_ne_zero_iff.mp hi.1) i (Finset.mem_univ _)
  have hh := (Moderate.slow ((h.small i).slow hd)).mul (Moderate.inverse hd hm hn i)
  rwa [← hw,mul_assoc,mul_inv_cancel₀ he,mul_one] at hh

/-- The pairing argument only needs an algebraic dual kernel test and lower
bounds for two products on one rational quotient. -/
theorem Reduced.vanish_with [Nonempty τ] (h : Reduced x y l a)
    (hd : Huge (gauge x)) (c : Coordinates y Q E)
    (hz : ∀ {v : Space κ}, AlgV v → (y.comp E) v = 0 → v = 0)
    (hx' : ∀ {P : MapV κ τ}, AlgMap P → Function.Bijective P →
      ¬Small (gauge x) (∏ i, P (Q x) i))
    (hy' : ∀ {D : MapV κ τ}, AlgMap D → Function.Bijective D →
      ModerateV (gauge x) (entries (y.comp E)) →
      ¬Small (gauge x) (∏ i, D (entries (y.comp E)) i)) : y = 0 := by
  obtain ⟨P,D,hp,hd',hP,hD,he,hx⟩ := h.pair_with hd c hz
  have h₁ := hx' hp hP
  have ha := h.cost hd hx (Moderate.map hd (Moderate.id x) (hp.comp c.proj.alg).std) h₁
  have hv : ModerateV (gauge x) (entries (y.comp E)) := by
    intro i
    rw [entries,LinearMap.comp_apply,← h.eq,LinearMap.sum_apply]
    exact Moderate.sum hd fun j _ =>
      (ha j).mul (Moderate.lim hd ((h.alg j).std (c.lift (unitV_zed i)).std).lim)
  have h₂ := hy' hd' hD hv
  rw [he] at h₂
  have hh := small_product (v := fun i => a i * P (Q x) i) hd (fun i => by rw [hx];exact h.small i)
  rw [Finset.prod_mul_distrib] at hh
  have hi := (not_small_iff hd).mp h₁
  have hj := (not_small_iff hd).mp h₂
  exact False.elim ((not_small_iff hd).mpr
    ⟨mul_ne_zero hj.1 hi.1,by rw [mul_inv];exact hj.2.mul hi.2⟩ hh)

theorem Reduced.vanish (h : Reduced x y l a) (H : ProductSchmidt) (hg : Generic x)
    (hz : HIntV x) (hd : Huge (gauge x)) (hy : HIntV (entries y)) : y = 0 := by
  cases isEmpty_or_nonempty τ with
  | inl ht => rw [← h.eq,Finset.sum_of_isEmpty]
  | inr ht =>
    obtain ⟨κ,_,Q,E,c⟩ := coordinates y
    exact h.vanish_with hd c
      (fun {_} hv => dual_kernel (generic_of_independent c.dual) (c.integers hy) hv.std)
      (fun {_} hp hP => projected H hd c.proj (c.generic hg) hz hp hP)
      (fun {_} hp hP hv => H hd (generic_of_independent c.dual) (c.integers hy) hv hp hP)

theorem frame_of_schmidt (H : ProductSchmidt) : AffineFrame := by
  apply frame
  intro ι τ _ _ x a l hg hz hd hl hs hy
  obtain ⟨κ,_,k,b,h⟩ := reduce (x := x) (l := l) (a := a) ⟨hl,hs,rfl⟩
  exact h.vanish H hg hz hd hy

#print axioms frame_of_schmidt
end CubicMin.Pivot
