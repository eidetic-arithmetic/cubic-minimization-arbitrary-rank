import CubicQPieces

/-! Arithmetic on the guarded fractions and splitting by the sign of the numerator. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

variable {f g : A → ℝ}

theorem Expr.add (h : Expr A f) (k : Expr A g) : Expr A (fun p => f p + g p) := by
  refine h.binary k (fun a b =>
    (plus (times a.1 b.2) (times b.1 a.2),times a.2 b.2)) (·+·) ?_ ?_
  · exact fun ha hb => (c_plus (c_times ha.fst hb.snd) (c_times hb.fst ha.snd)).pair
      (c_times ha.snd hb.snd)
  rintro v a b _ _ ⟨ha,rfl⟩ ⟨hb,rfl⟩
  simp only [valid,read_times,read_plus]
  refine ⟨mul_pos ha hb,?_⟩
  rw [div_add_div _ _ ha.ne' hb.ne']
  ring

theorem Expr.sub (h : Expr A f) (k : Expr A g) : Expr A (fun p => f p - g p) := by
  refine h.binary k (fun a b =>
    (minus (times a.1 b.2) (times b.1 a.2),times a.2 b.2)) (·-·) ?_ ?_
  · exact fun ha hb => (c_minus (c_times ha.fst hb.snd) (c_times hb.fst ha.snd)).pair
      (c_times ha.snd hb.snd)
  rintro v a b _ _ ⟨ha,rfl⟩ ⟨hb,rfl⟩
  simp only [valid,read_times,read_minus]
  refine ⟨mul_pos ha hb,?_⟩
  rw [div_sub_div _ _ ha.ne' hb.ne']
  ring

theorem Expr.mul (h : Expr A f) (k : Expr A g) : Expr A (fun p => f p * g p) := by
  refine h.binary k (fun a b => (times a.1 b.1,times a.2 b.2)) (·*·) ?_ ?_
  · exact fun ha hb => (c_times ha.fst hb.fst).pair (c_times ha.snd hb.snd)
  rintro v a b _ _ ⟨ha,rfl⟩ ⟨hb,rfl⟩
  simp only [valid,read_times]
  exact ⟨mul_pos ha hb,(div_mul_div_comm ..).symm⟩

def splitAtSign (n z t : Frac → Frac) (a : Piece) : Code :=
  [((true,flip a.2.1)::a.1,n a.2),((false,a.2.1)::a.1,z a.2),((true,a.2.1)::a.1,t a.2)]

def Numeric (n : Frac → Frac) := ∀ {α : Type} {c : α → ℕ} {a : α → Frac},
   Reads c a → Reads c (fun p => n (a p))

theorem Expr.splitSign (h : Expr A f) {fn : ℝ → ℝ} (n z t : Frac → Frac)
    (hn : Numeric n) (hz : Numeric z) (ht : Numeric t)
    (en : ∀ {v a x}, valid v a x → read v a.1 < 0 → valid v (n a) (fn x))
    (ez : ∀ {v a x}, valid v a x → read v a.1 = 0 → valid v (z a) (fn x))
    (et : ∀ {v a x}, valid v a x → 0 < read v a.1 → valid v (t a) (fn x)) :
    Expr A (fun p => fn (f p)) := by
  obtain ⟨u,hu,eu⟩ := h
  refine ⟨fun p => (u p).flatMap (splitAtSign n z t),?_,fun p => ?_⟩
  · refine hu.flat ?_
    intro σ d j hj a ha
    exact ((((Reads.const true).pair (c_flip ha.snd.fst)).cons ha.fst).pair (hn ha.snd)).cons
      (((((Reads.const false).pair ha.snd.fst).cons ha.fst).pair (hz ha.snd)).cons
        ((((Reads.const true).pair ha.snd.fst).cons ha.fst).pair (ht ha.snd)).singleton)
  constructor
  · obtain ⟨a,ha,pa⟩ := (eu p).1
    have hh : ∃ w ∈ splitAtSign n z t a, pass (A.env p) w.1 := by
      have aux (c : Atom) : pass (A.env p) (c::a.1) ↔ RealQE.accepts c.1 (read (A.env p) c.2) := by
        rw [pass,List.forall_mem_cons]
        exact and_iff_left pa
      simp [splitAtSign,aux,RealQE.accepts]
      exact lt_trichotomy _ _
    obtain ⟨w,hw,pw⟩ := hh
    exact ⟨w,List.mem_flatMap.mpr ⟨a,ha,hw⟩,pw⟩
  intro w hw pw
  obtain ⟨a,ha,hwa⟩ := List.mem_flatMap.mp hw
  simp only [splitAtSign,List.mem_cons,List.not_mem_nil,or_false] at hwa
  rcases hwa with rfl|rfl|rfl
  · simp only [pass,List.forall_mem_cons] at pw
    exact en ((eu p).2 a ha pw.2) (by simpa [RealQE.accepts] using pw.1)
  · simp only [pass,List.forall_mem_cons] at pw
    exact ez ((eu p).2 a ha pw.2) (by simpa [RealQE.accepts] using pw.1)
  · simp only [pass,List.forall_mem_cons] at pw
    exact et ((eu p).2 a ha pw.2) (by simpa [RealQE.accepts] using pw.1)

#print axioms Expr.add
#print axioms Expr.splitSign
end CubicMin.Machine.QE
