import CubicRealPieces

/-! Totalized inversion and sign split the guard into three subcases.
Only a strict test on the final numerator is needed for the output. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open MvPolynomial
variable {Γ : Type} {f : Env Γ → ℝ} {p : Env Γ → Prop}

namespace Pieces

def splitOn (a : Pieces f) (op : ℝ → ℝ) (hz : op 0 = 0)
    (up dn : Piece Γ → Poly Γ × Poly Γ)
    (pos : ∀ (y : Env Γ) (r : Piece Γ), 0 < read y r.den → 0 < read y r.num →
      0 < read y (up r).2 ∧ op (read y r.num / read y r.den) =
        read y (up r).1 / read y (up r).2)
    (neg : ∀ (y : Env Γ) (r : Piece Γ), 0 < read y r.den → read y r.num < 0 →
      0 < read y (dn r).2 ∧ op (read y r.num / read y r.den) =
        read y (dn r).1 / read y (dn r).2) :
    Pieces (fun y => op (f y)) where
  data := a.data.flatMap fun r =>
    [⟨(false,r.num)::r.onSet,0,1⟩,
     ⟨(true,r.num)::r.onSet,(up r).1,(up r).2⟩,
     ⟨(true,-r.num)::r.onSet,(dn r).1,(dn r).2⟩]
  total := by
    intro y
    obtain ⟨r,hr,h⟩ := a.total y
    rcases lt_trichotomy (read y r.num) 0 with ht|ht|ht
    · exact ⟨_,List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
        (strict_spec ..).mpr ⟨by rw [map_neg];exact neg_pos.mpr ht,h⟩⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_self⟩,(zero_spec ..).mpr ⟨ht,h⟩⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_of_mem _ List.mem_cons_self⟩,
        (strict_spec ..).mpr ⟨ht,h⟩⟩
  sound := by
    intro y t ht
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · intro h
      obtain ⟨he,h⟩ := (zero_spec ..).mp h
      simp [Piece.valid,(a.sound y r hr h).2,he,hz]
    · intro h
      obtain ⟨he,h⟩ := (strict_spec ..).mp h
      obtain ⟨hd,h'⟩ := a.sound y r hr h
      rw [h']
      exact pos y r hd he
    · intro h
      obtain ⟨he,h⟩ := (strict_spec ..).mp h
      rw [map_neg,neg_pos] at he
      obtain ⟨hd,h'⟩ := a.sound y r hr h
      rw [h']
      exact neg y r hd he

def inv (a : Pieces f) : Pieces (fun y => (f y)⁻¹) :=
  a.splitOn (·⁻¹) (inv_zero) (fun r => (r.den,r.num)) (fun r => (-r.den,-r.num))
    (fun y r _ hn => ⟨hn,inv_div ..⟩) fun y r _ hn => by
      simp [hn,inv_div]

def sign (a : Pieces f) : Pieces (fun y => sg (f y)) :=
  a.splitOn sg sg_zero (fun _ => (1,1)) (fun _ => (-1,1))
    (fun y r hd hn => by simp [sg_pos (div_pos hn hd)])
    fun y r hd hn => by simp [sg_neg (div_neg_of_neg_of_pos hn hd)]

end Pieces

def Code.pieces (a : Code f) : Pieces f := by
  induction a with
  | var i => exact .single (X i) fun _ => (read_X ..).symm
  | lit x h => exact .single (C ⟨x,h⟩) fun _ => (read_C _ ⟨x,h⟩).symm
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | inv _ a => exact a.inv
  | sign _ a => exact a.sign

def clauses (a : Test p) : List (Clause Γ) :=
  a.pieces.data.map fun r => (true,r.num)::r.onSet

theorem clauses_spec (a : Test p) (y : Env Γ) :
    (∃ r ∈ clauses a, matchesAll r y) ↔ p y := by
  refine Iff.trans ?_ (flag_pos (p := p y))
  constructor
  · rintro ⟨l,hl,h⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
    obtain ⟨ht,h⟩ := (strict_spec ..).mp h
    obtain ⟨hd,he⟩ := a.pieces.sound y r hr h
    rw [he]
    exact div_pos ht hd
  · intro h
    obtain ⟨r,hr,h'⟩ := a.pieces.total y
    obtain ⟨hd,he⟩ := a.pieces.sound y r hr h'
    rw [he] at h
    exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,
      (strict_spec ..).mpr ⟨(div_pos_iff_of_pos_right hd).mp h,h'⟩⟩

#print axioms clauses_spec
end CubicMin.RealQE
