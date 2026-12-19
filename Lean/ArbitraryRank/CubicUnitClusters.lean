import CubicTransfer

/-! Partition a finite tuple of unit sequences by constant ratios
along the ultrafilter. A regular tuple can be summed class by class.
Every original term remains a fixed multiple of the corresponding
class sum, including the term used for comparison. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.UnitEstimate
open Filter Finset
variable {K ι : Type} [Field K] {x y z : ℕ → Kˣ}

def Related (x y : ℕ → Kˣ) : Prop := ∃ a : Kˣ, ∀ᶠ n in along, x n = a * y n

theorem Related.refl (x : ℕ → Kˣ) : Related x x :=
  ⟨1,Eventually.of_forall fun _ => (one_mul _).symm⟩

theorem Related.symm (h : Related x y) : Related y x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a⁻¹,ha.mono fun n hn => by rw [hn,inv_mul_cancel_left]⟩

theorem Related.trans (h : Related x y) (g : Related y z) : Related x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a*b,(ha.and hb).mono fun n hn => by rw [hn.1,hn.2,mul_assoc]⟩

theorem fixed_choice {α : Type} [Finite α] {p : ℕ → α → Prop}
    (h : ∀ᶠ n in along, ∃ i, p n i) : ∃ i, ∀ᶠ n in along, p n i := by
  by_contra! hn
  have he : ∀ᶠ n in along, ∀ i, ¬p n i :=
    eventually_all.mpr hn
  obtain ⟨n,⟨i,hi⟩,hf⟩ := (h.and he).exists
  exact hf i hi

def Separate (v : ι → ℕ → Kˣ) : Prop := ∀ i j, Related (v i) (v j) → i = j

def Regular (v : ι → Kˣ) : Prop :=
  ∀ s : Finset ι, s.Nonempty → ∑ i ∈ s, (v i : K) ≠ 0

variable [Fintype ι] {v : ι → ℕ → Kˣ}

theorem clusters (h : ∀ᶠ n in along, Regular (fun i => v i n)) :
    ∃ (κ : Type) (_ : Fintype κ) (p : ι → κ) (w : κ → ι) (b : κ → Kˣ) (a : ι → Kˣ),
      Separate (fun j n => b j * v (w j) n) ∧ ∀ᶠ n in along,
        (∑ i, (v i n : K)) = (∑ j, ((b j * v (w j) n : Kˣ) : K)) ∧
        ∀ i, v i n = a i * (b (p i) * v (w (p i)) n) := by
  classical
  let s : Setoid ι := {
    r := fun i j => Related (v i) (v j)
    iseqv := ⟨fun i => Related.refl _,fun h => h.symm,fun h g => h.trans g⟩ }
  let κ := Quotient s
  let p : ι → κ := Quotient.mk s
  let w : κ → ι := Quotient.out
  let : Fintype κ := Fintype.ofFinite _
  have hp (j) : p (w j) = j := Quotient.out_eq _
  have he (i) : Related (v i) (v (w (p i))) := Quotient.exact (hp _).symm
  unfold Related at he
  choose c hc using he
  have hh : ∀ᶠ n in along, ∀ i, v i n = c i * v (w (p i)) n := eventually_all.mpr hc
  let f := fun j => Finset.univ.filter (fun i => p i = j)
  let d := fun j => ∑ i ∈ f j, (c i : K)
  have hs (n) (hn : ∀ i, v i n = c i * v (w (p i)) n) (j) :
      ∑ i ∈ f j, (v i n : K) = d j * v (w j) n := by
    unfold d
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hn,(Finset.mem_filter.mp hi).2,Units.val_mul]
  have hd (j) : d j ≠ 0 := by
    obtain ⟨n,hn,hr⟩ := (hh.and h).exists
    have hh' := hr (f j) ⟨w j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp j⟩⟩
    rw [hs n hn] at hh'
    exact left_ne_zero_of_mul hh'
  let b := fun j => Units.mk0 (d j) (hd j)
  refine ⟨κ,inferInstance,p,w,b,fun i => c i / b (p i),?_,?_⟩
  · intro i j hrel
    have ha (j) : Related (fun n => b j * v (w j) n) (v (w j)) :=
      ⟨b j,Eventually.of_forall fun _ => rfl⟩
    have hb : p (w i) = p (w j) := Quotient.sound ((ha i).symm.trans (hrel.trans (ha j)))
    rwa [hp,hp] at hb
  · filter_upwards [hh] with n hn
    refine ⟨?_,fun i => by rw [hn,← mul_assoc,div_mul_cancel]⟩
    rw [← Finset.sum_fiberwise Finset.univ p (fun i => (v i n : K))]
    exact Finset.sum_congr rfl fun j _ => hs n hn j

#print axioms clusters
end CubicMin.UnitEstimate
