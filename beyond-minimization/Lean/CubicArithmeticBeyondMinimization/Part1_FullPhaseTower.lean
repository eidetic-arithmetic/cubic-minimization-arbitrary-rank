/-
  FullPhaseCubic.lean  --  Lean 4.36.0, `import Std` only, no `sorry`, no `native_decide`.

  Formalizes the algebraic core of "Full-Phase Cubic Operators and Exponential Sums":

  * an abstract commutative group `G` of positions and an integer-valued
    function `f : G → Int`, read modulo an arbitrary additive subgroup
    `D ⊆ Int` (for the paper, `D = mℤ`; any modulus, including `2^k` and `3^k`);
  * the first-difference cocycle law  g_{k+l}(x) = g_k(x+l) + g_l(x);
  * the three-stage tower  Per ≤ K₁ ≤ K  with every stage closed under
    `0`, `+`, `-`, and the characterization  Per = {k ∈ K₁ : c_k ∈ D};
  * additivity of the stage-2 map k ↦ B_k on K and of the stage-3 map k ↦ c_k on K₁;
  * the Myhill–Nerode theorem: two positions give the same phase after every
    translation iff their difference is a period;
  * the separating-word bounds: a stage-3 pair is separated by the empty word,
    a stage-2 pair by a word of length ≤ 1, a stage-1 pair by one of the four
    corners of a square (pointwise length ≤ 2);
  * the index product  |V|/|Per| = [V:K][K:K₁][K₁:Per]  proved UNCONDITIONALLY
    for any finite abelian group via a self-contained proof of Lagrange's
    theorem (no Mathlib, no Lagrange hypotheses);
  * `ZMod (n+1)` (`Fin (n+1)`) instantiated as a finite abelian group `FinAbG`;
  * the stage-3 character-killing theorem for any translation-invariant,
    homogeneous summation functional valued in a ring without zero divisors;
  * a concrete kernel-checked instance in ℤ[i] for 2x³ + x modulo 4.
-/
import Std

namespace FullPhaseCubic

/-! ## Abstract commutative groups (no Mathlib) -/

class AbG (G : Type) where
  add : G → G → G
  zero : G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  add_zero : ∀ a : G, add a zero = a
  add_neg : ∀ a : G, add a (neg a) = zero

variable {G : Type} [AbG G]

local infixl:65 " +ᵍ " => AbG.add
local notation "𝟘" => AbG.zero
local prefix:max "⊖" => AbG.neg

theorem zero_add' (a : G) : 𝟘 +ᵍ a = a := by
  rw [AbG.add_comm]; exact AbG.add_zero a

theorem add_left_comm' (a b c : G) : a +ᵍ (b +ᵍ c) = b +ᵍ (a +ᵍ c) := by
  rw [← AbG.add_assoc, AbG.add_comm a b, AbG.add_assoc]

theorem add_neg_cancel_right' (a b : G) : (a +ᵍ ⊖ b) +ᵍ b = a := by
  rw [AbG.add_assoc, AbG.add_comm (⊖ b) b, AbG.add_neg, AbG.add_zero]

theorem add_cancel_neg' (a b : G) : (a +ᵍ b) +ᵍ ⊖ b = a := by
  rw [AbG.add_assoc, AbG.add_neg, AbG.add_zero]

/-! ## Value subgroups `D ⊆ ℤ` (e.g. `D = mℤ`) -/

structure IntSub where
  mem : Int → Prop
  zero_mem : mem 0
  add_mem : ∀ {a b : Int}, mem a → mem b → mem (a + b)
  neg_mem : ∀ {a : Int}, mem a → mem (-a)

namespace IntSub
variable (D : IntSub)

theorem sub_mem {a b : Int} (ha : D.mem a) (hb : D.mem b) : D.mem (a - b) := by
  have h := D.add_mem ha (D.neg_mem hb)
  rwa [← Int.sub_eq_add_neg] at h

theorem congr {a b : Int} (h : a = b) (ha : D.mem a) : D.mem b := h ▸ ha

/-- `mℤ` for an arbitrary integer modulus `m` (no invertibility of 2 or 6 is used). -/
def multiples (m : Int) : IntSub where
  mem a := ∃ t, a = m * t
  zero_mem := ⟨0, by simp⟩
  add_mem := by
    rintro a b ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, by rw [Int.mul_add]⟩
  neg_mem := by
    rintro a ⟨s, rfl⟩
    exact ⟨-s, by rw [Int.mul_neg]⟩
end IntSub

/-! ## Differences and the tower -/

/-- first difference `g_k(x) = f(x+k) - f(x)` -/
def g (f : G → Int) (k x : G) : Int := f (x +ᵍ k) - f x

/-- second difference of a function `h` at `x` in directions `b, c` -/
def dd (h : G → Int) (x b c : G) : Int :=
  h ((x +ᵍ b) +ᵍ c) - h (x +ᵍ b) - h (x +ᵍ c) + h x

variable (f : G → Int) (D : IntSub)

/-- periods: translations preserving the phase everywhere -/
def Per (k : G) : Prop := ∀ x, D.mem (g f k x)
/-- stage 1: `g_k` has vanishing second differences (curvature kernel) -/
def K (k : G) : Prop := ∀ x b c, D.mem (dd (g f k) x b c)
/-- stage 2: `g_k` is constant -/
def K1 (k : G) : Prop := K f D k ∧ ∀ x, D.mem (g f k x - g f k 𝟘)

/-- The cocycle identity `g_{k+l}(x) = g_k(x+l) + g_l(x)`, exactly over ℤ. -/
theorem cocycle (k l x : G) : g f (k +ᵍ l) x = g f k (x +ᵍ l) + g f l x := by
  unfold g
  have : x +ᵍ (k +ᵍ l) = (x +ᵍ l) +ᵍ k := by
    rw [AbG.add_comm k l, ← AbG.add_assoc]
  rw [this]; omega

theorem g_zero (x : G) : g f 𝟘 x = 0 := by
  unfold g; rw [AbG.add_zero]; omega

theorem g_neg (k x : G) : g f (⊖ k) x = - g f k (x +ᵍ ⊖ k) := by
  unfold g; rw [add_neg_cancel_right']; omega

/-! ### the inclusions -/

theorem per_K1 {k : G} (h : Per f D k) : K1 f D k := by
  refine ⟨fun x b c => ?_, fun x => D.sub_mem (h x) (h 𝟘)⟩
  unfold dd
  exact D.add_mem (D.sub_mem (D.sub_mem (h _) (h _)) (h _)) (h _)

theorem K1_K {k : G} (h : K1 f D k) : K f D k := h.1

theorem per_iff (k : G) : Per f D k ↔ (K1 f D k ∧ D.mem (g f k 𝟘)) := by
  constructor
  · intro h; exact ⟨per_K1 f D h, h 𝟘⟩
  · rintro ⟨h1, h0⟩ x
    exact D.congr (by omega) (D.add_mem (h1.2 x) h0)

/-! ### each stage is a subgroup -/

theorem per_zero : Per f D 𝟘 := fun x => by rw [g_zero]; exact D.zero_mem

theorem per_add {k l : G} (hk : Per f D k) (hl : Per f D l) : Per f D (k +ᵍ l) := fun x => by
  rw [cocycle]; exact D.add_mem (hk _) (hl _)

theorem per_neg {k : G} (hk : Per f D k) : Per f D (⊖ k) := fun x => by
  rw [g_neg]; exact D.neg_mem (hk _)

theorem dd_cocycle (k l x b c : G) :
    dd (g f (k +ᵍ l)) x b c = dd (g f k) (x +ᵍ l) b c + dd (g f l) x b c := by
  unfold dd
  simp only [cocycle]
  have e1 : ((x +ᵍ b) +ᵍ c) +ᵍ l = ((x +ᵍ l) +ᵍ b) +ᵍ c := by
    simp only [AbG.add_assoc, AbG.add_comm l]
  have e2 : (x +ᵍ b) +ᵍ l = (x +ᵍ l) +ᵍ b := by
    simp only [AbG.add_assoc, AbG.add_comm l]
  have e3 : (x +ᵍ c) +ᵍ l = (x +ᵍ l) +ᵍ c := by
    simp only [AbG.add_assoc, AbG.add_comm l]
  rw [e1, e2, e3]; omega

theorem K_zero : K f D 𝟘 := fun x b c => by
  unfold dd; simp only [g_zero]; exact D.congr (by omega) D.zero_mem

theorem K_add {k l : G} (hk : K f D k) (hl : K f D l) : K f D (k +ᵍ l) := fun x b c => by
  rw [dd_cocycle]; exact D.add_mem (hk _ _ _) (hl _ _ _)

theorem K_neg {k : G} (hk : K f D k) : K f D (⊖ k) := fun x b c => by
  have h := D.neg_mem (hk (x +ᵍ ⊖ k) b c)
  unfold dd at *
  simp only [g_neg]
  have e1 : ((x +ᵍ b) +ᵍ c) +ᵍ ⊖ k = ((x +ᵍ ⊖ k) +ᵍ b) +ᵍ c := by
    simp only [AbG.add_assoc, AbG.add_comm (⊖ k)]
  have e2 : (x +ᵍ b) +ᵍ ⊖ k = (x +ᵍ ⊖ k) +ᵍ b := by
    simp only [AbG.add_assoc, AbG.add_comm (⊖ k)]
  have e3 : (x +ᵍ c) +ᵍ ⊖ k = (x +ᵍ ⊖ k) +ᵍ c := by
    simp only [AbG.add_assoc, AbG.add_comm (⊖ k)]
  rw [e1, e2, e3]
  exact D.congr (by omega) h

theorem K1_zero : K1 f D 𝟘 := per_K1 f D (per_zero f D)

theorem K1_add {k l : G} (hk : K1 f D k) (hl : K1 f D l) : K1 f D (k +ᵍ l) := by
  refine ⟨K_add f D hk.1 hl.1, fun x => ?_⟩
  rw [cocycle, cocycle]
  rw [zero_add']
  have a := D.sub_mem (hk.2 (x +ᵍ l)) (hk.2 l)
  exact D.congr (by omega) (D.add_mem a (hl.2 x))

theorem K1_neg {k : G} (hk : K1 f D k) : K1 f D (⊖ k) := by
  refine ⟨K_neg f D hk.1, fun x => ?_⟩
  rw [g_neg, g_neg, zero_add']
  have a := D.sub_mem (hk.2 (x +ᵍ ⊖ k)) (hk.2 (⊖ k))
  exact D.congr (by omega) (D.neg_mem a)

/-! ### the stage maps are additive -/

/-- stage 2: `B_k(x) = g_k(x) - g_k(0)` -/
def B (k x : G) : Int := g f k x - g f k 𝟘

/-- On `K`, each `B_k` is additive in `x` (mod `D`). -/
theorem B_additive_in_x {k : G} (hk : K f D k) (x y : G) :
    D.mem (B f k (x +ᵍ y) - B f k x - B f k y) := by
  have h := hk 𝟘 x y
  unfold dd at h; unfold B
  simp only [zero_add'] at h
  exact D.congr (by omega) h

/-- On `K`, `k ↦ B_k` is additive (mod `D`). -/
theorem B_additive_in_k {k l : G} (hk : K f D k) (x : G) :
    D.mem (B f (k +ᵍ l) x - B f k x - B f l x) := by
  unfold B
  rw [cocycle, cocycle, zero_add']
  have h := hk 𝟘 x l
  unfold dd at h
  simp only [zero_add'] at h
  exact D.congr (by omega) h

/-- stage 3: `c_k = g_k(0)` is additive on `K₁` (mod `D`). -/
theorem c_additive {k l : G} (hk : K1 f D k) :
    D.mem (g f (k +ᵍ l) 𝟘 - g f k 𝟘 - g f l 𝟘) := by
  rw [cocycle, zero_add']
  exact D.congr (by omega) (hk.2 l)

/-- `K₁` is exactly the kernel of `k ↦ B_k` inside `K`. -/
theorem K1_iff_B (k : G) : K1 f D k ↔ (K f D k ∧ ∀ x, D.mem (B f k x)) := Iff.rfl

/-! ## Myhill–Nerode: the full-phase congruence -/

/-- Positions `x, y` are phase-equivalent if every translation gives equal phases. -/
def PhaseEq (x y : G) : Prop := ∀ w, D.mem (f (y +ᵍ w) - f (x +ᵍ w))

theorem nerode (x k : G) : PhaseEq f D x (x +ᵍ k) ↔ Per f D k := by
  constructor
  · intro h z
    have e : (x +ᵍ k) +ᵍ (z +ᵍ ⊖ x) = z +ᵍ k := by
      rw [AbG.add_comm (x +ᵍ k), AbG.add_assoc, ← AbG.add_assoc (⊖ x),
          AbG.add_comm (⊖ x) x, AbG.add_neg, zero_add']
    have e' : x +ᵍ (z +ᵍ ⊖ x) = z := by
      rw [add_left_comm', AbG.add_neg, AbG.add_zero]
    have := h (z +ᵍ ⊖ x)
    rw [e, e'] at this
    exact this
  · intro h w
    have e : (x +ᵍ k) +ᵍ w = (x +ᵍ w) +ᵍ k := by
      rw [AbG.add_assoc, AbG.add_comm k w, ← AbG.add_assoc]
    rw [e]; exact h (x +ᵍ w)

/-! ## Separating words (pointwise) -/

/-- Stage 3: if `k ∈ K₁` and `c_k ∉ D`, the empty word separates `x` from `x+k`. -/
theorem sep_stage3 {k : G} (hk : K1 f D k) (hc : ¬ D.mem (g f k 𝟘)) (x : G) :
    ¬ D.mem (g f k x) := by
  intro hx
  exact hc (D.congr (by omega) (D.sub_mem hx (hk.2 x)))

/-- Stage 2: if `B_k(b) ∉ D`, then `x` or `x+b` already separates. -/
theorem sep_stage2 {k b : G} (hk : K f D k) (hB : ¬ D.mem (B f k b)) (x : G) :
    ¬ D.mem (g f k x) ∨ ¬ D.mem (g f k (x +ᵍ b)) := by
  -- B_k(x+b) - B_k(x) = B_k(b) (mod D), so g_k(x+b) - g_k(x) = B_k(b) (mod D)
  by_cases h1 : D.mem (g f k x)
  · right; intro h2
    have a := B_additive_in_x f D hk x b
    unfold B at a hB
    exact hB (D.congr (by omega) (D.sub_mem (D.sub_mem h2 h1) a))
  · left; exact h1

/-- Stage 1: if a second difference of `g_k` at `x` is not in `D`, one of the
    four corners `x, x+b, x+c, x+b+c` separates (pointwise length ≤ 2). -/
theorem sep_stage1 {k x b c : G} (h : ¬ D.mem (dd (g f k) x b c)) :
    ¬ D.mem (g f k x) ∨ ¬ D.mem (g f k (x +ᵍ b)) ∨ ¬ D.mem (g f k (x +ᵍ c)) ∨
      ¬ D.mem (g f k ((x +ᵍ b) +ᵍ c)) := by
  by_cases h1 : D.mem (g f k x)
  · by_cases h2 : D.mem (g f k (x +ᵍ b))
    · by_cases h3 : D.mem (g f k (x +ᵍ c))
      · right; right; right; intro h4
        unfold dd at h
        exact h (D.add_mem (D.sub_mem (D.sub_mem h4 h2) h3) h1)
      · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

/-! ## The index product -/

/-- If Lagrange gives `|V| = d₁|K|`, `|K| = d₂|K₁|`, `|K₁| = d₃|Per|`, then
    `|V| = (d₁ d₂ d₃)|Per|`, i.e. `N_phase = [V:K][K:K₁][K₁:Per]`. -/
theorem index_product (V Kc K1c P d1 d2 d3 : Nat)
    (h1 : V = d1 * Kc) (h2 : Kc = d2 * K1c) (h3 : K1c = d3 * P) :
    V = (d1 * d2 * d3) * P := by
  subst h1 h2 h3; simp only [Nat.mul_assoc]

theorem nphase_eq (V P d1 d2 d3 : Nat) (hP : 0 < P) (h : V = (d1 * d2 * d3) * P) :
    V / P = d1 * d2 * d3 := by
  subst h; exact Nat.mul_div_cancel _ hP

/-! ## Stage-3 character killing -/

/-- Abstract summation: a homogeneous functional invariant under translation by `k`. -/
structure Summation (G R : Type) [AbG G] [Mul R] where
  sum : (G → R) → R
  shift : ∀ (h : G → R) (k : G), sum (fun x => h (x +ᵍ k)) = sum h
  homog : ∀ (u : R) (h : G → R), sum (fun x => u * h x) = u * sum h

/-- If translation by `k` multiplies every phase by the same `u ≠ 1`, and `R` has
    no zero divisors in the form `u * s = s → u = 1 ∨ s = 0`, the sum vanishes. -/
theorem character_killing {R : Type} [Mul R] [OfNat R 0] [OfNat R 1]
    (sm : Summation G R) (φ : G → R) (k : G) (u : R)
    (hshift : ∀ x, φ (x +ᵍ k) = u * φ x) (hu : u ≠ 1)
    (domain : ∀ s : R, u * s = s → u = 1 ∨ s = 0) :
    sm.sum φ = 0 := by
  have h1 : sm.sum (fun x => φ (x +ᵍ k)) = sm.sum φ := sm.shift φ k
  have h2 : sm.sum (fun x => φ (x +ᵍ k)) = u * sm.sum φ := by
    rw [show (fun x => φ (x +ᵍ k)) = (fun x => u * φ x) from funext hshift]
    exact sm.homog u φ
  rcases domain _ (h2 ▸ h1) with h | h
  · exact absurd h hu
  · exact h

/-- **Stage-3 Character-Killing Bridge:**
If `k ∈ K1 f D` (so `g f k x - g f k 0 ∈ D` for all `x`) and `χ : Int → R` is a multiplicative
character constant on `D`-cosets with `χ (g f k 0) ≠ 1`, then the complete exponential sum
`sm.sum (fun x => χ (f x))` vanishes identically. -/
theorem k1_character_killing {R : Type} [Mul R] [OfNat R 0] [OfNat R 1]
    (f : G → Int) (D : IntSub) (sm : Summation G R) (χ : Int → R)
    (hadd : ∀ a b : Int, χ (a + b) = χ a * χ b)
    (hD : ∀ a b : Int, D.mem (a - b) → χ a = χ b)
    (k : G) (hk : K1 f D k) (hchi : χ (g f k 𝟘) ≠ 1)
    (domain : ∀ s : R, χ (g f k 𝟘) * s = s → χ (g f k 𝟘) = 1 ∨ s = 0) :
    sm.sum (fun x => χ (f x)) = 0 := by
  apply character_killing sm (fun x => χ (f x)) k (χ (g f k 𝟘)) _ hchi domain
  intro x
  have hstep : f (x +ᵍ k) = g f k x + f x := by
    unfold g; omega
  have hcos : D.mem (g f k x - g f k 𝟘) := hk.2 x
  rw [hstep, hadd, hD (g f k x) (g f k 𝟘) hcos]

/-! ## A kernel-checked instance: 2x³ + x modulo 4 in ℤ[i] -/

/-- Gaussian integers, enough to hold fourth roots of unity exactly. -/
structure GI where
  re : Int
  im : Int
deriving DecidableEq, Repr

instance : Mul GI := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : Add GI := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : OfNat GI 0 := ⟨⟨0, 0⟩⟩
instance : OfNat GI 1 := ⟨⟨1, 0⟩⟩

/-- `i^t`, `t mod 4` -/
def ipow (t : Nat) : GI :=
  match t % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

def F4 (x : Nat) : Nat := (2 * x ^ 3 + x) % 4

/-- the complete sum `S_4(2x³+x) = Σ_{x mod 4} i^{2x³+x}` -/
def S4 : GI := (List.range 4).foldl (fun s x => s + ipow (F4 x)) 0

/-- `k = 2` is a stage-3 period defect: `F(x+2) - F(x) ≡ 2 (mod 4)` for every `x`. -/
theorem x3x_shift : ∀ x : Fin 4, (F4 ((x.val + 2) % 4) + 4 - F4 x.val) % 4 = 2 := by decide

/-- ... hence the sum is zero, checked by the kernel. -/
theorem x3x_sum_zero : S4 = 0 := by decide

/-- whereas for `x³` modulo 4 the sum is `2` (no stage-2 or stage-3 kill). -/
def S4' : GI := (List.range 4).foldl (fun s x => s + ipow ((x ^ 3) % 4)) 0
theorem x3_sum : S4' = ⟨2, 0⟩ := by decide

/-! ## Finite abelian groups, Lagrange's theorem, and unconditional index product -/

/-- A finite abelian group equipped with a duplicate-free enumeration of all elements. -/
class FinAbG (G : Type) extends AbG G where
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems

section Lagrange
variable {G : Type} [FinAbG G] [DecidableEq G]

/-- Cardinality of a decidable predicate on `G`. -/
def card (P : G → Prop) [DecidablePred P] : Nat :=
  (FinAbG.elems (G := G)).filter (fun x => decide (P x)) |>.length

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, l.length = (l.filter p).length + (l.filter (fun x => !p x)).length
  | [] => by simp
  | a :: t => by
    have ih := length_filter_add_not p t
    cases hp : p a <;> simp [hp, ih] <;> omega

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    have ha : a ∈ l₂ := hsub a (by simp)
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_nt : a ∉ t := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha_nt (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hle := nodup_length_le_of_subset hnd_t hsub'
    have her : (l₂.erase a).length + 1 = l₂.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_length_eq_of_equiv {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.length = l₂.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset h1 (fun x hx => (heq x).mp hx))
    (nodup_length_le_of_subset h2 (fun x hx => (heq x).mpr hx))

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hinj ht⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact ha (hinj b a hfb ▸ hb)

omit [DecidableEq G] in
private theorem sub_right_inj (a x y : G) (h : x +ᵍ ⊖ a = y +ᵍ ⊖ a) : x = y := by
  have h' : (x +ᵍ ⊖ a) +ᵍ a = (y +ᵍ ⊖ a) +ᵍ a := congrArg (fun z => z +ᵍ a) h
  rwa [add_neg_cancel_right', add_neg_cancel_right'] at h'

/-- Every coset `a + H` has the same cardinality as `H`. -/
theorem coset_card_eq (H : G → Prop) [DecidablePred H] (a : G) :
    ((FinAbG.elems (G := G)).filter (fun x => decide (H (x +ᵍ ⊖ a)))).length = card H := by
  unfold card
  let l₁ := (FinAbG.elems (G := G)).filter (fun x => decide (H (x +ᵍ ⊖ a)))
  let l₂ := (FinAbG.elems (G := G)).filter (fun x => decide (H x))
  have hnd1 : (l₁.map (fun x => x +ᵍ ⊖ a)).Nodup :=
    nodup_map_of_inj (sub_right_inj a) (FinAbG.nodup.filter _)
  have hnd2 : l₂.Nodup := FinAbG.nodup.filter _
  have heq : ∀ y, y ∈ l₁.map (fun x => x +ᵍ ⊖ a) ↔ y ∈ l₂ := by
    intro y
    constructor
    · intro hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hx' : H (x +ᵍ ⊖ a) := of_decide_eq_true (List.mem_filter.mp hx).2
      exact List.mem_filter.mpr ⟨FinAbG.complete _, decide_eq_true hx'⟩
    · intro hy
      have hy' : H y := of_decide_eq_true (List.mem_filter.mp hy).2
      refine List.mem_map.mpr ⟨y +ᵍ a, ?_, add_cancel_neg' y a⟩
      refine List.mem_filter.mpr ⟨FinAbG.complete _, ?_⟩
      rw [add_cancel_neg']
      exact decide_eq_true hy'
  have hlen := nodup_length_eq_of_equiv hnd1 hnd2 heq
  simpa using hlen

/-- Subgroup closure predicate. -/
structure IsSubgroup (H : G → Prop) : Prop where
  zero_mem : H 𝟘
  add_mem : ∀ {a b}, H a → H b → H (a +ᵍ b)
  neg_mem : ∀ {a}, H a → H (⊖ a)

omit [DecidableEq G] in
private theorem neg_sub_eq (x y : G) : ⊖ (x +ᵍ ⊖ y) = y +ᵍ ⊖ x := by
  have h1 : (x +ᵍ ⊖ y) +ᵍ (y +ᵍ ⊖ x) = 𝟘 := by
    calc (x +ᵍ ⊖ y) +ᵍ (y +ᵍ ⊖ x)
        = ((x +ᵍ ⊖ y) +ᵍ y) +ᵍ ⊖ x := by rw [← AbG.add_assoc]
      _ = x +ᵍ ⊖ x := by rw [add_neg_cancel_right']
      _ = 𝟘 := AbG.add_neg x
  have h2 : (⊖ (x +ᵍ ⊖ y)) +ᵍ ((x +ᵍ ⊖ y) +ᵍ (y +ᵍ ⊖ x)) = ⊖ (x +ᵍ ⊖ y) := by
    rw [h1, AbG.add_zero]
  rw [← AbG.add_assoc, AbG.add_comm (⊖ (x +ᵍ ⊖ y)), AbG.add_neg, zero_add'] at h2
  exact h2.symm

private theorem coset_closed_divides (H : G → Prop) [DecidablePred H] (hH : IsSubgroup H) :
    ∀ n : Nat, ∀ L : List G, L.length ≤ n → L.Nodup →
      (∀ x, x ∈ L → ∀ h, H h → x +ᵍ h ∈ L) →
      ∃ q : Nat, L.length = q * card H
  | 0, L, hlen, _, _ => by
    have : L.length = 0 := Nat.eq_zero_of_le_zero hlen
    exact ⟨0, by simp [this]⟩
  | n + 1, [], _, _, _ => ⟨0, by simp⟩
  | n + 1, a :: t, hlen, hnd, hclosed => by
    let L := a :: t
    let p : G → Bool := fun x => decide (H (x +ᵍ ⊖ a))
    let Lin := L.filter p
    let Lout := L.filter (fun x => !p x)
    have hsplit : (a :: t).length = Lin.length + Lout.length := length_filter_add_not p L
    -- Lin has the exact same elements as the coset a + H
    have hnd_in : Lin.Nodup := hnd.filter _
    have hnd_coset : ((FinAbG.elems (G := G)).filter p).Nodup := FinAbG.nodup.filter _
    have heq_in : ∀ x, x ∈ Lin ↔ x ∈ (FinAbG.elems (G := G)).filter p := by
      intro x
      constructor
      · intro hx
        exact List.mem_filter.mpr ⟨FinAbG.complete x, (List.mem_filter.mp hx).2⟩
      · intro hx
        have hpx : H (x +ᵍ ⊖ a) := of_decide_eq_true (List.mem_filter.mp hx).2
        have hxa : a +ᵍ (x +ᵍ ⊖ a) = x := by
          rw [AbG.add_comm a, add_neg_cancel_right']
        have hxL : x ∈ L := hxa ▸ hclosed a (by simp) (x +ᵍ ⊖ a) hpx
        exact List.mem_filter.mpr ⟨hxL, (List.mem_filter.mp hx).2⟩
    have hlen_in : Lin.length = card H := by
      rw [nodup_length_eq_of_equiv hnd_in hnd_coset heq_in]
      exact coset_card_eq H a
    -- a ∈ Lin, so Lin.length ≥ 1, hence Lout.length ≤ n
    have ha_p : p a = true := by
      simp only [p, AbG.add_neg]
      exact decide_eq_true hH.zero_mem
    have ha_in : a ∈ Lin := List.mem_filter.mpr ⟨by simp [L], ha_p⟩
    have hpos_in : 0 < Lin.length := List.length_pos_of_mem ha_in
    have hlen_out : Lout.length ≤ n := by omega
    -- Lout is also closed under H-cosets
    have hclosed_out : ∀ x, x ∈ Lout → ∀ h, H h → x +ᵍ h ∈ Lout := by
      intro x hx h hh
      have hxL : x ∈ L := (List.mem_filter.mp hx).1
      have hxnp : p x = false := by
        have := (List.mem_filter.mp hx).2
        cases hpx : p x <;> simp_all
      refine List.mem_filter.mpr ⟨hclosed x hxL h hh, ?_⟩
      cases hpxh : p (x +ᵍ h)
      · rfl
      · exfalso
        have hmem : H ((x +ᵍ h) +ᵍ ⊖ a) := of_decide_eq_true hpxh
        have heq_e : ((x +ᵍ h) +ᵍ ⊖ a) +ᵍ ⊖ h = x +ᵍ ⊖ a := by
          calc ((x +ᵍ h) +ᵍ ⊖ a) +ᵍ ⊖ h
              = (x +ᵍ h) +ᵍ (⊖ a +ᵍ ⊖ h) := AbG.add_assoc _ _ _
            _ = (x +ᵍ h) +ᵍ (⊖ h +ᵍ ⊖ a) := by rw [AbG.add_comm (⊖ a)]
            _ = ((x +ᵍ h) +ᵍ ⊖ h) +ᵍ ⊖ a := (AbG.add_assoc _ _ _).symm
            _ = x +ᵍ ⊖ a := by rw [add_cancel_neg']
        have hxa : H (x +ᵍ ⊖ a) := heq_e ▸ hH.add_mem hmem (hH.neg_mem hh)
        have : p x = true := decide_eq_true hxa
        rw [hxnp] at this; exact Bool.noConfusion this
    rcases coset_closed_divides H hH n Lout hlen_out (hnd.filter _) hclosed_out with ⟨q, hq⟩
    exact ⟨q + 1, by rw [hsplit, hlen_in, hq, Nat.add_mul, Nat.one_mul, Nat.add_comm]⟩

/-- **Lagrange's theorem** for nested subgroups `H ≤ K` of a finite abelian group `G`. -/
theorem lagrange_sub {H K : G → Prop} [DecidablePred H] [DecidablePred K]
    (hH : IsSubgroup H) (hK : IsSubgroup K) (hsub : ∀ x, H x → K x) :
    card K = (card K / card H) * card H := by
  let L := (FinAbG.elems (G := G)).filter (fun x => decide (K x))
  have hclosed : ∀ x, x ∈ L → ∀ h, H h → x +ᵍ h ∈ L := by
    intro x hx h hh
    have hxK : K x := of_decide_eq_true (List.mem_filter.mp hx).2
    exact List.mem_filter.mpr ⟨FinAbG.complete _, decide_eq_true (hK.add_mem hxK (hsub h hh))⟩
  rcases coset_closed_divides H hH L.length L (Nat.le_refl _) (FinAbG.nodup.filter _) hclosed with ⟨q, hq⟩
  have hpos : 0 < card H := by
    unfold card
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨FinAbG.complete 𝟘, decide_eq_true hH.zero_mem⟩)
  have hcardK : card K = q * card H := hq
  rw [hcardK, Nat.mul_div_cancel _ hpos]

omit [DecidableEq G] in
/-- `card (fun _ => True) = FinAbG.elems.length`. -/
theorem card_univ : card (G := G) (fun _ => True) = (FinAbG.elems (G := G)).length := by
  unfold card; simp

/-- **Unconditional index product** for the full-phase period tower on any finite abelian group:
    `|G| / |Per| = (|G| / |K|) * (|K| / |K₁|) * (|K₁| / |Per|)` with ZERO Lagrange hypotheses. -/
theorem nphase_eq_unconditional (f : G → Int) (D : IntSub)
    [DecidablePred (K f D)] [DecidablePred (K1 f D)] [DecidablePred (Per f D)] :
    (FinAbG.elems (G := G)).length / card (Per f D) =
      ((FinAbG.elems (G := G)).length / card (K f D)) *
      (card (K f D) / card (K1 f D)) *
      (card (K1 f D) / card (Per f D)) := by
  have hUniv : IsSubgroup (fun _ : G => True) := ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩
  have hK : IsSubgroup (K f D) := ⟨K_zero f D, fun ha hb => K_add f D ha hb, fun ha => K_neg f D ha⟩
  have hK1 : IsSubgroup (K1 f D) := ⟨K1_zero f D, fun ha hb => K1_add f D ha hb, fun ha => K1_neg f D ha⟩
  have hPer : IsSubgroup (Per f D) := ⟨per_zero f D, fun ha hb => per_add f D ha hb, fun ha => per_neg f D ha⟩
  have h1 := lagrange_sub hK hUniv (fun _ _ => trivial)
  have h2 := lagrange_sub hK1 hK (fun _ h => K1_K f D h)
  have h3 := lagrange_sub hPer hK1 (fun _ h => per_K1 f D h)
  rw [card_univ] at h1
  have hposP : 0 < card (Per f D) := by
    unfold card
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨FinAbG.complete 𝟘, decide_eq_true (per_zero f D)⟩)
  exact nphase_eq _ _ _ _ _ hposP (index_product _ _ _ _ _ _ _ h1 h2 h3)

end Lagrange

/-! ## Concrete `ZMod (n + 1)` instance (`Fin (n + 1)`) -/

instance (n : Nat) : AbG (Fin (n + 1)) where
  add a b := ⟨(a.val + b.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  zero := ⟨0, Nat.succ_pos n⟩
  neg a := ⟨(n + 1 - a.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  add_assoc a b c := by
    apply Fin.ext
    change ((a.val + b.val) % (n + 1) + c.val) % (n + 1) = (a.val + (b.val + c.val) % (n + 1)) % (n + 1)
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; simp [Nat.add_comm]
  add_zero a := by
    apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
  add_neg a := by
    apply Fin.ext
    change (a.val + (n + 1 - a.val) % (n + 1)) % (n + 1) = 0
    have hlt := a.isLt
    by_cases h0 : a.val = 0
    · simp [h0]
    · have hlt2 : n + 1 - a.val < n + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt2]
      have : a.val + (n + 1 - a.val) = n + 1 := by omega
      rw [this, Nat.mod_self]

instance (n : Nat) : FinAbG (Fin (n + 1)) where
  elems := List.finRange (n + 1)
  nodup := List.nodup_finRange (n + 1)
  complete := List.mem_finRange

end FullPhaseCubic
