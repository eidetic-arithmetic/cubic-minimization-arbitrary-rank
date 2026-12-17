import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-! Integer polynomial identities and modular transcripts for cubic norm certificates. -/
namespace CubicNormCertificates

abbrev Vec := Fin 3 → ℤ
abbrev Key := ℕ × ℕ × ℕ
abbrev Terms := List (Key × ℤ)

def mon (k : Key) (x : Vec) := x 0 ^ k.1 * x 1 ^ k.2.1 * x 2 ^ k.2.2
def plusKey (a b : Key) : Key := (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2)

theorem mon_add (a b : Key) (x : Vec) : mon (plusKey a b) x = mon a x * mon b x := by
  simp only [mon, plusKey, pow_add]
  ring

def total (p : Terms) (x : Vec) : ℤ := (p.map fun t => t.2 * mon t.1 x).sum
def coeff (p : Terms) (k : Key) : ℤ := (p.map fun t => if t.1 = k then t.2 else 0).sum
def support (p : Terms) : Finset Key := (p.map Prod.fst).toFinset

theorem collect (p : Terms) (S : Finset Key) (h : ∀ t ∈ p, t.1 ∈ S) (x : Vec) :
    total p x = ∑ k ∈ S, coeff p k * mon k x := by
  induction p with
  | nil => simp [total, coeff]
  | cons t p ih =>
    have ht := h t (List.mem_cons_self ..)
    have hp := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [total, List.map_cons, List.sum_cons] at hp ⊢
    rw [hp]
    simp only [coeff, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq, if_pos ht]

def same (p q : Terms) : Bool := decide (∀ k ∈ support (p++q), coeff p k = coeff q k)

theorem same_sound {p q : Terms} (h : same p q = true) (x : Vec) : total p x = total q x := by
  let S := support (p++q)
  have hp : ∀ t ∈ p, t.1 ∈ S := by
    intro t ht
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_left _ ht,rfl⟩)
  have hq : ∀ t ∈ q, t.1 ∈ S := by
    intro t ht
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_right _ ht,rfl⟩)
  rw [collect p S hp,collect q S hq]
  apply Finset.sum_congr rfl
  intro k hk
  have hs : ∀ k ∈ support (p++q), coeff p k = coeff q k := of_decide_eq_true h
  have e := hs k hk
  rw [e]

def times (p q : Terms) : Terms :=
  p.flatMap fun a => q.map fun b => (plusKey a.1 b.1, a.2*b.2)

theorem total_append (p q : Terms) (x : Vec) : total (p++q) x = total p x + total q x := by
  simp [total]

theorem total_times (p q : Terms) (x : Vec) : total (times p q) x = total p x * total q x := by
  induction p with
  | nil => simp [times,total]
  | cons a p ih =>
    simp only [times,List.flatMap_cons,total_append] at *
    rw [ih]
    have one : total (q.map fun b => (plusKey a.1 b.1, a.2*b.2)) x =
        (a.2*mon a.1 x)*total q x := by
      clear ih
      induction q with
      | nil => simp [total]
      | cons b bs iq =>
        simp only [List.map_cons,total,List.sum_cons] at iq ⊢
        rw [iq,mon_add]; ring
    rw [one]
    simp only [total,List.map_cons,List.sum_cons]; ring

inductive Expr where
  | c (v : ℤ)
  | var (i : Fin 3)
  | add (p q : Expr)
  | mul (p q : Expr)
deriving Repr, DecidableEq

namespace Expr
def val (x : Vec) : Expr → ℤ
  | .c z => z
  | .var j => x j
  | .add a b => val x a + val x b
  | .mul a b => val x a * val x b

def sub (u : Fin 3 → Expr) : Expr → Expr
  | .c z => .c z
  | .var j => u j
  | .add a b => .add (sub u a) (sub u b)
  | .mul a b => .mul (sub u a) (sub u b)

theorem val_sub (u : Fin 3 → Expr) (p : Expr) (x : Vec) :
    val x (sub u p) = val (fun j => val x (u j)) p := by
  induction p <;> simp_all [sub,val]

def expand : Expr → Terms
  | .c z => [((0,0,0),z)]
  | .var i => [(![(1,0,0),(0,1,0),(0,0,1)] i,1)]
  | .add a b => expand a ++ expand b
  | .mul a b => times (expand a) (expand b)

theorem expand_ok (p : Expr) (x : Vec) : total p.expand x = p.val x := by
  induction p with
  | c z => simp [expand,total,mon,val]
  | var j => fin_cases j <;> simp [expand,total,mon,val]
  | add p q hp hq => simp [expand,total_append,hp,hq,val]
  | mul p q hp hq => simp [expand,total_times,hp,hq,val]

def equal (p q : Expr) := same p.expand q.expand

theorem equal_sound {p q : Expr} (h : equal p q = true) (x : Vec) : val x p = val x q := by
  simpa only [expand_ok] using same_sound h x

theorem val_modEq {m : ℤ} {x y : Vec} (h : ∀ i, Int.ModEq m (x i) (y i)) (p : Expr) :
    Int.ModEq m (val x p) (val y p) := by
  induction p with
  | c z => rfl
  | var i => exact h i
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq
end Expr

abbrev Map3 := Fin 3 → Expr
def applyMap (u : Map3) (x : Vec) : Vec := fun i => (u i).val x
def reduce (m : ℤ) (x : Vec) : Vec := fun j => x j % m

structure Step where
  form : Expr
  quad : Map3

def walk (m : ℤ) (p : Expr) (r : Vec) : List Step → Option (Expr × Vec)
  | [] => some (p,r)
  | s::rest =>
    if (s.form.sub s.quad).equal (.mul p p) then
      walk m s.form (reduce m (applyMap s.quad r)) rest
    else none

def expandPoint (x : Vec) : List Step → Vec
  | [] => x
  | s::rest => expandPoint (applyMap s.quad x) rest

theorem walk_sound {m : ℤ} {steps : List Step} {p g : Expr} {x r v : Vec}
    (start : p.val x = 1) (hmod : ∀ i, Int.ModEq m (x i) (r i))
    (pass : walk m p r steps = some (g,v)) :
    g.val (expandPoint x steps) = 1 ∧ ∀ i, Int.ModEq m (expandPoint x steps i) (v i) := by
  induction steps generalizing p x r with
  | nil =>
    have H : (p,r) = (g,v) := Option.some.inj pass
    have h1 := congrArg Prod.fst H
    have h2 := congrArg Prod.snd H
    simp only at h1 h2
    subst g; subst v
    exact ⟨start,hmod⟩
  | cons s rest ih =>
    simp only [walk] at pass
    split at pass
    next hid =>
      apply ih (p := s.form) (r := reduce m (applyMap s.quad r)) _ _ pass
      · have z := Expr.equal_sound hid x
        simpa only [Expr.val_sub,Expr.val,applyMap,start,mul_one] using z
      · intro i
        change Int.ModEq m ((s.quad i).val x) (((s.quad i).val r) % m)
        simpa [Int.ModEq] using (Expr.val_modEq hmod (s.quad i))
    next => contradiction

/-- The endpoint tests transport a small modular answer to an exact integer vector. -/
theorem endpoint {m n : ℤ} {steps : List Step} {p g norm : Expr} {x r v : Vec} (B : Map3)
    (start : p.val x = 1) (hmod : ∀ i, Int.ModEq m (x i) (r i))
    (pass : walk m p r steps = some (g,v))
    (last : (norm.sub B).equal (.mul (.c n) g) = true) :
    ∃ z : Vec, norm.val z = n ∧ ∀ i, Int.ModEq m (z i) (applyMap B v i) := by
  obtain ⟨hg,hr⟩ := walk_sound start hmod pass
  refine ⟨applyMap B (expandPoint x steps),?_,fun i => Expr.val_modEq hr (B i)⟩
  have hz := Expr.equal_sound last (expandPoint x steps)
  simpa only [Expr.val_sub,Expr.val,applyMap,hg,mul_one] using hz

end CubicNormCertificates

