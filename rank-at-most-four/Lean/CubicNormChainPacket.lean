import CubicNormChainBudget

namespace CubicNormChainPacket
open CubicNormChainCircuit CubicNormChainBudget CubicNormGates CubicSignedGates
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates
open CubicIdealHeights CubicShortCertificates CubicOrderBalance CubicBalancedGenerators
open scoped Matrix
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

abbrev Head := (Fin 3 × Fin 3) ⊕ Unit ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3
abbrev Row := Fin 10 ⊕ (Fin 3 × Fin 6) ⊕ Fin 3 ⊕ Fin 3
abbrev Position (k : ℕ) := Head ⊕ Fin k × Row
abbrev Block (w : ℕ) := List.Vector Bool w × List.Vector Bool w
abbrev Packet (k w : ℕ) := Position k → Block w

def read {w} (z : Block w) : ZWord := (z.1.val,z.2.val)
theorem width_read {w} (z : Block w) : width (read z)=w := by simp [read,CubicSignedGates.width,z.1.property,z.2.property]
private theorem binary_len (w n : ℕ) : (CubicSignedGates.binary w n).length=w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [CubicSignedGates.binary,ih]
def block (w : ℕ) (z : ℤ) : Block w :=
  (⟨_,binary_len w z.toNat⟩,⟨_,binary_len w (-z).toNat⟩)
theorem fixed_length (S : ℕ) :
    Fintype.card (Position (steps S))*2*B S=witnessBits S := by
  simp [Position,Head,Row,witnessBits]; ring

def stage {α} (f : Row → α) : Stage α :=
  ⟨fun i => f (.inl i),fun i j => f (.inr (.inl (i,j))),
    fun i => f (.inr (.inr (.inl i))),fun i => f (.inr (.inr (.inr i)))⟩

def top {α} (p : Pin → α) (h : Head → α) : Pin → α
  | .claimed => h (.inr (.inl ()))
  | .output i j => h (.inl (i,j))
  | .lift i => h (.inr (.inr (.inl i)))
  | j => p j

def pin (a b c : ℤ) (A : Mat) (off : Vec) (T : ℤ) : env
  | .a => a | .b => b | .c => c | .matrix i j => A i j | .offset i => off i | .ceiling => T | _ => 0

def program {k w} (p : Pin → ZWord) (v : Packet k w) :=
  let h := fun j => read (v (.inl j))
  let ss := List.ofFn (fun (i : Fin k) => stage (fun j => read (v (.inr (i,j)))))
  CubicNormChainCircuit.binary (top p h) (fun i => h (.inr (.inr (.inr (.inl i)))))
    (fun i => h (.inr (.inr (.inr (.inr i))))) ss

def pack (w : ℕ) (d : Dense) (r q : Vec) (ss : List (Stage ℤ)) : Packet ss.length w :=
  let ent : Head → ℤ := Sum.elim (fun ij => d.output ij.1 ij.2)
    (Sum.elim (fun _ => d.value) (Sum.elim d.residueLift (Sum.elim r q)))
  let line (s : Stage ℤ) : Row → ℤ := Sum.elim s.cubic (Sum.elim (fun ij => s.quad ij.1 ij.2) (Sum.elim s.after s.quot))
  fun j => block w (Sum.elim ent (fun ij => line (ss.get ij.1) ij.2) j)

theorem pack_spec (a b c : ℤ) (A : Mat) (off : Vec) (T : ℤ) (w : ℕ) (d : Dense) (r q : Vec) (ss : List (Stage ℤ)) :
    let e := encode w
    program (e ∘ pin a b c A off T) (pack w d r q ss)=
      CubicNormChainCircuit.binary (e ∘ header a b c A off T d) (e ∘ r) (e ∘ q) (ss.map (Stage.map e)) := by
  let e := encode w
  unfold program
  have rows : (List.ofFn (fun (i : Fin ss.length) => stage (fun j => read (pack w d r q ss (.inr (i,j))))))=
      ss.map (Stage.map e) := by
    calc
      _ = List.ofFn (fun i => (ss.get i).map e) := rfl
      _ = _ := by
        change List.ofFn (Stage.map e ∘ ss.get)=_
        rw [← List.map_ofFn ss.get (Stage.map e),List.ofFn_get]
  rw [rows]
  have eq : top (e ∘ pin a b c A off T) (fun j => read (pack w d r q ss (.inl j))) =
      e ∘ header a b c A off T d := by funext i; cases i <;> rfl
  dsimp only; dsimp only [e] at eq; rw [eq]; rfl

def check (S : ℕ) (a b c : ℤ) (A : Mat) (off : Vec) (T : ℤ) (v : Packet (steps S) (B S)) :=
  program (encode (B S) ∘ pin a b c A off T) v

private theorem fits_jobs {k w} (p : Pin → ZWord) (v : Packet k w) (hp : ∀ i,width (p i)≤w) :
    let h := fun j => read (v (.inl j))
    let ss := List.ofFn (fun (i : Fin k) => stage (fun j => read (v (.inr (i,j)))))
    ∀ j∈jobs (top p h) (fun i => h (.inr (.inr (.inr (.inl i)))))
      (fun i => h (.inr (.inr (.inr (.inr i))))) ss,∀ i,width (j.2 i)≤w := by
  apply bounded_jobs (fun z => CubicSignedGates.width z≤w)
  · intro j; cases j <;> first | apply hp | exact (width_read _).le
  · exact fun _ => (width_read _).le
  · exact fun _ => (width_read _).le
  · intro s hs; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨fun _ => (width_read _).le,fun _ _ => (width_read _).le,fun _ => (width_read _).le,fun _ => (width_read _).le⟩

theorem measured {k w} (p : Pin → ZWord) (v : Packet k w) (hp : ∀ i,width (p i)≤w) :
    (program p v).2≤(k+2)*(constantWork*(w+1)^2) := by
  simpa only [program,List.length_ofFn] using (binary_spec _ _ _ _ w (fits_jobs p v hp)).2

theorem program_congr {k w} (p q : Pin → ZWord) (v : Packet k w)
    (hp : ∀ j,width (p j)≤w) (hq : ∀ j,width (q j)≤w) (same : ∀ j,val (p j)=val (q j)) :
    (program p v).1=(program q v).1 := by
  apply Bool.eq_iff_iff.mpr
  unfold program; dsimp only
  rw [(binary_spec _ _ _ _ w (fits_jobs p v hp)).1,(binary_spec _ _ _ _ w (fits_jobs q v hq)).1]
  have he : (val ∘ top p (fun j => read (v (.inl j))))=val ∘ top q (fun j => read (v (.inl j))) := by
    funext j; cases j <;> first | rfl | apply same
  rw [he]

theorem read_sound {k w} (p : Pin → ZWord) (v : Packet k w) (hp : ∀ j,width (p j)≤w)
    (md : (mat (val ∘ p)).det≠0) (h : (program p v).1=true) :
    ∃ y : Vec,0<(N (val ∘ p)).val ((fun i => val (p (.offset i)))+(mat (val ∘ p)).mulVec y) ∧
      (N (val ∘ p)).val ((fun i => val (p (.offset i)))+(mat (val ∘ p)).mulVec y)≤val (p .ceiling) :=
  sound (val ∘ top p (fun j => read (v (.inl j)))) md _ _ _ ((binary_spec _ _ _ _ w (fits_jobs p v hp)).1.mp h)

/-- The actual fixed binary witness space and counted checker for a soluble
positive cubic norm in a translated full lattice. -/
theorem exact {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off : Vec) (md : A.det≠0) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (hA : SmallMat ((2:ℤ)^S) A) (ho : Small ((2:ℤ)^S) off) (T : ℤ) (hT : |T|≤(2:ℤ)^S) :
    (∃ y : Vec,0<(orderNorm a b c).val (off+A.mulVec y) ∧ (orderNorm a b c).val (off+A.mulVec y)≤T) ↔
    ∃ v : Packet (steps S) (B S),(check S a b c A off T v).1=true ∧
      (check S a b c A off T v).2≤gateBudget S := by
  let p := pin a b c A off T
  let e := encode (B S)
  have fit (j) : |p j|≤(2:ℤ)^S := by
    cases j <;> first | exact ha | exact hb | exact hc | exact hT | apply hA | apply ho | exact abs_zero.le.trans (by positivity)
  have spec (j) := encode_spec (B S) (p j) (show (p j).natAbs<2^B S by
    have small : (p j).natAbs≤2^S := by exact_mod_cast (show ((p j).natAbs:ℤ)≤2^S by simpa using fit j)
    exact small.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold B; omega)))
  constructor
  · rintro ⟨y,np,nh⟩
    obtain ⟨d,r,q,ss,value,len,bounds,pass,cost⟩ := short_binary σ A off y md S ha hb hc hA ho T np nh ((le_abs_self T).trans hT)
    let pkt := pack (B S) d r q ss
    have ok := pack_spec a b c A off T (B S) d r q ss
    have h : ∃ u : Packet ss.length (B S),(program (e ∘ p) u).1=true ∧ (program (e ∘ p) u).2≤gateBudget S :=
      ⟨pkt,by rw [show program (e ∘ p) pkt=_ from ok]; exact pass,by rw [show program (e ∘ p) pkt=_ from ok]; exact cost⟩
    let ExistsAt (k : ℕ) := ∃ u : Packet k (B S),(program (e ∘ p) u).1=true ∧ (program (e ∘ p) u).2≤gateBudget S
    exact Eq.mp (congrArg ExistsAt len) h
  · rintro ⟨w,pass,_⟩
    have eq : val ∘ (e ∘ p)=p := funext fun j => (spec j).1
    have m : (mat (val ∘ (e ∘ p))).det≠0 := by rw [eq]; exact md
    have z := read_sound (e ∘ p) w (fun j => (spec j).2.le) m pass
    let v := val ∘ (e ∘ p)
    change ∃ y : Vec,0<(N v).val ((fun i => v (.offset i))+(mat v).mulVec y) ∧
      (N v).val ((fun i => v (.offset i))+(mat v).mulVec y)≤v .ceiling at z
    change v=p at eq
    rw [eq] at z; exact z

end CubicNormChainPacket
