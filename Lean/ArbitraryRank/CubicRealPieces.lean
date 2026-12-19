import CubicRealCount
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Compile sign circuits to rational functions on a finite cover by
polynomial sign conditions. Each denominator is strictly positive on
its guard. No test of emptiness of the guard is needed. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open MvPolynomial
abbrev Poly (Γ : Type) := MvPolynomial Γ Coeff
abbrev Atom (Γ : Type) := Bool × Poly Γ
abbrev Clause (Γ : Type) := List (Atom Γ)

variable {Γ : Type} {f g : Env Γ → ℝ}

def read (y : Env Γ) : Poly Γ →+* ℝ := eval₂Hom (base.subtype : Coeff →+* ℝ) y
@[simp] theorem read_C (y : Env Γ) (c : Coeff) : read y (C c) = c := eval₂Hom_C _ _ _
@[simp] theorem read_X (y : Env Γ) (i : Γ) : read y (X i) = y i := by simp [read]

def matchesAll (l : Clause Γ) (y : Env Γ) :=
  ∀ a ∈ l, accepts a.1 (read y a.2)

@[simp] theorem append_spec (r s : Clause Γ) (y) :
    matchesAll (r++s) y ↔ matchesAll r y ∧ matchesAll s y := by
  simp only [matchesAll,List.forall_mem_append]

@[simp] theorem strict_spec (p : Poly Γ) (r : Clause Γ) (y) :
    matchesAll ((true,p)::r) y ↔ 0 < read y p ∧ matchesAll r y := by
  simp [matchesAll,accepts]

@[simp] theorem zero_spec (p : Poly Γ) (r : Clause Γ) (y) :
    matchesAll ((false,p)::r) y ↔ read y p = 0 ∧ matchesAll r y := by
  simp [matchesAll,accepts]

structure Piece (Γ : Type) where
  onSet : Clause Γ
  num : Poly Γ
  den : Poly Γ

def Piece.valid (a : Piece Γ) (y : Env Γ) (x : ℝ) :=
  0 < read y a.den ∧ x = read y a.num / read y a.den

structure Pieces (f : Env Γ → ℝ) where
  data : List (Piece Γ)
  total : ∀ y, ∃ a ∈ data, matchesAll a.onSet y
  sound : ∀ y, ∀ a ∈ data, matchesAll a.onSet y → a.valid y (f y)

namespace Pieces

def single (p : Poly Γ) (he : ∀ y, f y = read y p) : Pieces f where
  data := [⟨[],p,1⟩]
  total y := ⟨_,List.mem_cons_self,by simp [matchesAll]⟩
  sound := by
    intro y a ha _
    obtain rfl := List.mem_singleton.mp ha
    simp [Piece.valid,he]

def pair (a : Pieces f) (b : Pieces g) (op : ℝ → ℝ → ℝ)
    (num : Piece Γ → Piece Γ → Poly Γ)
    (rule : ∀ (y : Env Γ) (r s : Piece Γ), 0 < read y r.den → 0 < read y s.den →
       op (read y r.num / read y r.den) (read y s.num / read y s.den) =
         read y (num r s) / (read y r.den * read y s.den)) :
    Pieces (fun y => op (f y) (g y)) where
  data := (a.data ×ˢ b.data).map fun (r,s) =>
    ⟨r.onSet ++ s.onSet,num r s,r.den*s.den⟩
  total := by
    intro y
    obtain ⟨r,hr,h⟩ := a.total y
    obtain ⟨s,hs,k⟩ := b.total y
    exact ⟨_,List.mem_map.mpr ⟨(r,s),List.mem_product.mpr ⟨hr,hs⟩,rfl⟩,
      (append_spec ..).mpr ⟨h,k⟩⟩
  sound := by
    intro y t ht
    obtain ⟨⟨r,s⟩,hrs,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hr,hs⟩ := List.mem_product.mp hrs
    simp only [append_spec,Piece.valid,map_mul]
    rintro ⟨h,k⟩
    obtain ⟨hd,he⟩ := a.sound y r hr h
    obtain ⟨hd',he'⟩ := b.sound y s hs k
    rw [he,he']
    exact ⟨mul_pos hd hd',rule y r s hd hd'⟩

def add (a : Pieces f) (b : Pieces g) : Pieces (fun y => f y + g y) :=
  pair a b (· + ·) (fun r s => r.num*s.den + r.den*s.num)
    fun y r s h k => by rw [map_add,map_mul,map_mul,div_add_div _ _ h.ne' k.ne']

def sub (a : Pieces f) (b : Pieces g) : Pieces (fun y => f y - g y) :=
  pair a b (· - ·) (fun r s => r.num*s.den - r.den*s.num)
    fun y r s h k => by rw [map_sub,map_mul,map_mul,div_sub_div _ _ h.ne' k.ne']

def mul (a : Pieces f) (b : Pieces g) : Pieces (fun y => f y * g y) :=
  pair a b (· * ·) (fun r s => r.num*s.num)
    fun y r s _ _ => by rw [map_mul,div_mul_div_comm]

#print axioms pair
end Pieces
end CubicMin.RealQE
