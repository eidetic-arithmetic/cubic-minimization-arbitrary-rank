import CubicLoops
import CubicInput
import Mathlib.Logic.Equiv.Fin.Basic

/-! A total numerical presentation of all cubic inputs in all dimensions.
Malformed list codes denote the empty list. Missing coordinates denote
zero. An integer is represented by any pair of naturals with that difference. -/

set_option autoImplicit false
namespace CubicMin.Machine
open Encodable

def fieldList (z : ℕ) : List ℕ := (decode (α := List ℕ) z).getD []
def fieldAt (z i : ℕ) := ((fieldList z)[i]?).getD 0
def integer (z : ℕ) : ℤ := (z.unpair.1 : ℤ) - z.unpair.2
def signedCode (z : ℤ) : ℕ := Nat.pair z.toNat (-z).toNat

@[simp] theorem integer_signedCode (z) : integer (signedCode z) = z := by
  simp only [integer,signedCode,Nat.unpair_pair]
  omega

@[simp] theorem fieldList_encode (l : List ℕ) : fieldList (encode l) = l := by
  simp [fieldList]

def arrayCode {n : ℕ} (f : Fin n → ℕ) : ℕ := encode (List.ofFn f)

@[simp] theorem fieldAt_array {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    fieldAt (arrayCode v) i.val = v i := by
  unfold fieldAt arrayCode
  rw [fieldList_encode,List.getElem?_eq_getElem (by simp)]
  simp

def point (n z : ℕ) : Vec n := fun i => integer (fieldAt z i.val)
def pointCode {n : ℕ} (x : Vec n) : ℕ := arrayCode fun i => signedCode (x i)
@[simp] theorem point_code {n} (x : Vec n) : point n (pointCode x) = x := by
  funext i
  simp [point,pointCode]

def wall (n z : ℕ) : Wall n := ⟨point n z.unpair.1, integer z.unpair.2⟩
def wallCode {n : ℕ} (w : Wall n) : ℕ := Nat.pair (pointCode w.normal) (signedCode w.offset)
@[simp] theorem wall_code {n} (w : Wall n) : wall n (wallCode w) = w := by
  simp [wall,wallCode]

def col {n : ℕ} (i : Index n) := ((finSuccEquiv n).symm i).val

def tensor (n z : ℕ) : Tensor n :=
  fun i j k => integer (fieldAt (fieldAt (fieldAt z (col i)) (col j)) (col k))

def tensorCode {n : ℕ} (c : Tensor n) : ℕ :=
  arrayCode fun i => arrayCode fun j => arrayCode fun k =>
    signedCode (c (finSuccEquiv n i) (finSuccEquiv n j) (finSuccEquiv n k))

@[simp] theorem tensor_code {n} (c : Tensor n) : tensor n (tensorCode c) = c := by
  funext i j k
  simp only [tensor,tensorCode,col,fieldAt_array,Equiv.apply_symm_apply,integer_signedCode]

def parse (n z : ℕ) : Input n :=
  ⟨(fieldList z.unpair.1).map (wall n),tensor n z.unpair.2.unpair.1,z.unpair.2.unpair.2⟩

def body {n : ℕ} (q : Input n) : ℕ :=
  Nat.pair (encode (q.walls.map wallCode)) (Nat.pair (tensorCode q.coeff) q.denPred)

@[simp] theorem parse_body {n : ℕ} (q : Input n) : parse n (body q) = q := by
  have he : wall n ∘ wallCode = id := funext wall_code
  simp [parse,body,List.map_map,he]

def packInput {n : ℕ} (q : Input n) : ℕ := Nat.pair n (body q)
def unpack (z : ℕ) : Σ n, Input n := ⟨z.unpair.1,parse z.unpair.1 z.unpair.2⟩

@[simp] theorem unpack_pack {n : ℕ} (q : Input n) : unpack (packInput q) = ⟨n,q⟩ := by
  unfold unpack packInput
  rw [Nat.unpair_pair]
  exact congrArg (Sigma.mk n) (parse_body q)

variable {α : Type} {c z i : α → ℕ}

theorem Reads.fields (h : Reads c z) : Reads c (fun p => fieldList (z p)) :=
  h.map (Computable.decode.option_getD (Computable.const []))

theorem Reads.field (h : Reads c z) (hi : Reads c i) :
    Reads c (fun p => fieldAt (z p) (i p)) := h.fields.atD hi 0

#print axioms unpack_pack
end CubicMin.Machine
