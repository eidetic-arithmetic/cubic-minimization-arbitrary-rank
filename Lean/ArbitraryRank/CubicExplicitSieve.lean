import CubicExplicitArch
import CubicExplicitCertificate

/-! A finite real inequality valid on every integer point away from the bounded list of rational hyperplanes. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Relation UnitEstimate Hyperreal
open Fintype (card)
variable {ι : Type} [Fintype ι]


def FreeOf (c : ℕ) (z : Space ι) :=
  ∀ a : Space ι, ZedV a → Box c a → a ⬝ᵥ z = 0 → a = 0

theorem Short.stop {c : ℕ} {z : ι → ℤ} (h : Short z c) : ¬FreeOf c (zvec z) := by
  obtain ⟨a,ha,hb,he⟩ := h
  intro hf
  apply ha
  have ht : Box c (zvec a) := fun i => by unfold zvec;exact_mod_cast hb i
  have hq : zvec a ⬝ᵥ zvec z = 0 := by
    unfold dotProduct zvec
    unfold dotProduct at he
    exact_mod_cast he
  have hh := hf _ (zvec_zed a) ht hq
  exact funext fun i => Int.cast_eq_zero.mp (show (a i:ℝ*) = 0 from congrFun hh i)

def product (P : ι → Space ι) (z : Space ι) := ∏ i, P i ⬝ᵥ z

theorem product_eq {P : ι → Space ι} {E : IntermediateField ℚ Galois.K} {L : ι → ι → E}
    (h : ∀ i j, Galois.Rel (P i j) (L i j).val) (z : ι → ℤ) :
    coeRingHom (∏ i, reading E (L i ⬝ᵥ intVec E z)) = |product P (zvec z)| := by
  rw [product,map_prod,Finset.abs_prod]
  refine Finset.prod_congr rfl fun i _ => read_abs (rel_dot (h i) ?_)
  exact fun j => by
    change Galois.Rel (z j:ℝ*) (E.val ((z j):E))
    rw [map_intCast]
    exact Galois.Corresponds.int _

def joined (P Q : ι → Space ι) : ι ⊕ ι → ι → ℝ* := Sum.elim P Q

def Sieve (B n : ℕ) (P : ι → Space ι) (z : Space ι) :=
  FreeOf (archLimit (cap B) (card ι) n) z → z ≠ 0 →
    1 < |product P z|^(n+1) * gauge z

theorem sieve (A : EffectiveSubspace.Statement) (h₂ : 2 ≤ card ι)
    {P Q : ι → Space ι} (hp : ∀ i j, Alg (P i j)) (hq : ∀ i j, Alg (Q i j))
    (ht : Twin P Q) {B : ℕ} (hc : certifiedArray (joined P Q) B)
    {x : Space ι} (hx : ZedV x) (n : ℕ) : Sieve B n P x := by
  obtain ⟨z,rfl⟩ := hx.exact
  obtain ⟨D,d,f,h,he⟩ := hc.get
  choose L hl _ using fun i j => h.realize (hp i j) (he (.inl i) j)
  choose R hr _ using fun i j => h.realize (hq i j) (he (.inr i) j)
  intro hf hn
  have hz : z ≠ 0 := fun e => hn (by simp [e])
  by_contra! hb
  have hi : (∏ i, reading _ (L i ⬝ᵥ intVec _ z))^(n+1) * size z ≤ 1 := by
    apply coe_le_coe.mp
    change coeRingHom _ ≤ coeRingHom _
    rw [map_mul,map_pow,product_eq hl,size_gauge,map_one]
    exact hb
  exact (arch_short A h.data h₂ (ht.lift hl hr)
    (fun σ i j => h.all_heights (he (.inl i) j) (hl i j) σ)
    (reading _) hz (pos_size z).le (le_size z) hi).stop hf

#print axioms sieve
end CubicMin.Explicit
