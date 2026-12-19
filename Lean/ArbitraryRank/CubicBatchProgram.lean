import CubicCatalogRead

/-! Enumerate all values of the ring tests by uniform iteration, including singular coincidences. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {b : A → ℕ} {ι : A → Type} {s : Shape A ι} {v : (p : A) → Space (ι p)}

theorem Catalog.integers (hb : Knows A b) :
    Catalog A (scalar D A) (fun p x => Zed x ∧ |x| ≤ (b p:ℝ*)) := by
  refine (Catalog.over (decode := scalar D A) D (Shape.fin hb.succ) (R := fun _ i x =>
    x = (i.val:ℝ*) ∨ x = -(i.val:ℝ*)) ?_).congr ?_
  · intro B j hj _ hi
    rw [scalar_pull j hj]
    exact (Expr.nat hi).singleton.union (Expr.nat hi).neg.singleton
  intro p x
  constructor
  · rintro ⟨i,rfl|rfl⟩
    · exact ⟨⟨(i.val:ℤ),by simp⟩,by simpa using
        (Nat.cast_le (α := ℝ*) |>.mpr (Nat.le_of_lt_succ i.isLt))⟩
    exact ⟨⟨-(i.val:ℤ),by simp⟩,by simpa using
        (Nat.cast_le (α := ℝ*) |>.mpr (Nat.le_of_lt_succ i.isLt))⟩
  rintro ⟨⟨z,rfl⟩,ha⟩
  have he : (z.natAbs:ℝ*) = |(z:ℝ*)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have h' : z.natAbs ≤ b p := Nat.cast_le (α := ℝ*) |>.mp (he.trans_le ha)
  refine ⟨⟨_,Nat.lt_succ_of_le h'⟩,?_⟩
  rw [he]
  rcases le_total 0 (z:ℝ*) with h₁|h₁
  · exact Or.inl (abs_of_nonneg h₁).symm
  exact Or.inr (by rw [abs_of_nonpos h₁,neg_neg])

theorem Catalog.pairs {P : A → ℝ* → Prop} (h : Catalog A (scalar D A) P) :
    Catalog A (scalar D A) (fun p y => ∃ a c, P p a ∧ P p c ∧
      (y = a+c ∨ y = a-c ∨ y = a*c)) := by
  refine (h.bind D (e := scalar D A) (R := fun p a y =>
    ∃ c, P p c ∧ (y = a+c ∨ y = a-c ∨ y = a*c)) ?_).congr ?_
  · intro B j hj i ha _
    refine (h.pull j).bind D (R := fun p c y => y = scalar D A (j p) (i p) + c ∨
      y = scalar D A (j p) (i p) - c ∨ y = scalar D A (j p) (i p) * c) ?_
    intro C r hr _ hc _
    rw [show (fun p => scalar D A (j (r p))) = scalar D C from
      scalar_pull (j.thenDo r) (fun p => (hj _).trans (hr p))]
    have a := (Expr.fromCode j ha).pull r
    have c := Expr.fromCode (j.thenDo r) hc
    exact (a.add c).singleton.union ((a.sub c).singleton.union (a.mul c).singleton)
  intro p y
  exact ⟨fun ⟨a,ha,c,hc,e⟩ => ⟨a,c,ha,hc,e⟩,fun ⟨a,c,ha,hc,e⟩ => ⟨a,ha,c,hc,e⟩⟩

theorem Vector.batches (hv : Vector D s v) (hb : Knows A b) :
    Catalog A (scalar D A) (fun p => Batch (v p) (b p) (b p)) := by
  refine Catalog.iterate D (R := fun p => Batch (v p) (b p)) hb ?_ ?_
  · have h : Catalog A (scalar D A) (fun p x => ∃ i, x = v p i) := by
      refine Catalog.over D s (R := fun p i x => x = v p i) ?_
      intro B j hj i hi
      rw [scalar_pull j hj]
      exact (hv j i hi).singleton
    exact h.union (Catalog.integers hb)
  intro B j hj _ _ h
  rw [scalar_pull j hj] at h ⊢
  exact h.union h.pairs

theorem Vector.discreteAt (hv : Vector D s v) (hb : Knows A b) :
    Says D A (fun p => DiscreteAt (b p) (v p)) := by
  refine (hv.batches hb).all (Q := fun _ x => |x| < 1 → x = 0) ?_
  intro B j _ hi _
  have h := Expr.fromCode j hi
  exact (h.abs.lt Expr.one).imp (h.eq Expr.zero)

#print axioms Vector.batches
#print axioms Vector.discreteAt
end CubicMin.Machine
