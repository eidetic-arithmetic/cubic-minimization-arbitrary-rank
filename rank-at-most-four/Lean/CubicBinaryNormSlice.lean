import CubicFacetGates
import CubicNormChainPacket

namespace CubicBinaryNormSlice
open CubicSignedGates CubicGateArithmetic CubicGateFormulas CubicBitThreshold CubicRationalBitChecks CubicRawBitInput
open RationalProjection CubicPolyhedra CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicOrderBalance
open CubicNormPolyhedron CubicNormChainPacket CubicFacetSamples CubicFieldGuardGates
open CubicSampleGates CubicNormChainBudget CubicBalancedGenerators
open scoped Matrix
variable {n : ℕ}
set_option maxRecDepth 2048
set_option maxHeartbeats 700000
set_option pp.maxSteps 600

structure Chart (n : ℕ) (α : Type) where
  anchor : Fin n → α
  cols : Fin n → Fin 3 → α
  off : Fin 3 → α
  h : Slot → α
def Chart.matrix {α} (g : Chart n α) (i j : Fin 3) := g.h (.m i j)
def Chart.map {α β} (f : α → β) (g : Chart n α) : Chart n β :=
  ⟨f ∘ g.anchor,fun i => f ∘ g.cols i,f ∘ g.off,f ∘ g.h⟩
def Chart.bounded (g : Chart n ZWord) (w : ℕ) :=
  (∀ i,CubicSignedGates.width (g.anchor i)≤w) ∧ (∀ i j,CubicSignedGates.width (g.cols i j)≤w) ∧
  (∀ i,CubicSignedGates.width (g.off i)≤w) ∧ ∀ i,CubicSignedGates.width (g.h i)≤w
def publicPin (g : Chart n ZWord) : CubicNormGates.Pin → ZWord
  | .a => g.h .a | .b => g.h .b | .c => g.h .c | .ceiling => g.h .ceiling
  | .matrix i j => g.matrix i j | .offset i => g.off i | _ => ([],[])
def headEnv {α} (g : Chart n α) (D numT denT : α) : Slot → α
  | .denominator => D | .numT => numT | .denT => denT | i => g.h i

def normChain (g : Chart n ZWord) (w : ℕ) (v : Packet (steps w) (B w)) := program (publicPin g) v
def HeaderPass (g : Chart n ℤ) (f : Objective n) (t : Frac) :=
  Header (headEnv g (CubicClearInput.denom f) (val t.1) (val t.2))
def IdentityPass (g : Chart n ℤ) (f : Objective n) :=
  identityTest f g.anchor g.cols (g.h .a) (g.h .b) (g.h .c) g.matrix g.off (g.h .d) (g.h .gain) (g.h .bias)=true
def RowPass (g : Chart n ℤ) (r : RowCode n) (e : CubicFacetGates.Data ZWord) :=
  Matches (inequality r) g.anchor g.cols g.matrix g.off e.row ∧
    rowTest (g.h .a) (g.h .b) (g.h .c) e.row.inequality=true
def consumeHeader (g : Chart n ZWord) (ts : List (Term n)) (t : Frac) : Count Bool :=
  let D := accumulate (fun _ => ([],[])) ts
  let check := guard.bits (headEnv g D.1.2 t.1 t.2)
  (check.1,D.2+check.2)
def consumeIdentity (g : Chart n ZWord) (ts : List (Term n)) :=
  CubicSampleGates.verifier ts g.anchor g.cols g.off g.matrix (g.h .a) (g.h .b) (g.h .c) (g.h .gain) (g.h .bias) (g.h .d)
def consumeRows (g : Chart n ZWord) (rs : List (RowCode n)) (v : Fin rs.length → CubicFacetGates.Data ZWord) :=
  meet ((List.finRange rs.length).map fun j => CubicFacetGates.verify (rs.get j) (v j) g.anchor g.cols
    g.off g.matrix (g.h .a) (g.h .b) (g.h .c))
def verify (g : Chart n ZWord) (rs : List (RowCode n)) (ts : List (Term n)) (t : Frac)
    (w : ℕ) (v : Fin rs.length → CubicFacetGates.Data ZWord) (cert : Packet (steps w) (B w)) : Count Bool :=
  let a := consumeHeader g ts t; let b := consumeIdentity g ts
  let c := consumeRows g rs v; let d := normChain g w cert
  (a.1 && b.1 && c.1 && d.1,a.2+b.2+c.2+d.2+3)

def headerCost (m w : ℕ) := budget m w+guard.work*(words m w+w+1)^2
def gateBound (n m l w : ℕ) := headerCost l w+64*(sampleBudget n l w+1)+m*(CubicFacetGates.rowBudget n w+1)+gateBudget w+3

theorem header_spec (g : Chart n ZWord) (f : Objective n) (t : Frac) (w : ℕ)
    (hg : g.bounded w) (ht : bounded t w) (hf : ∀ t∈f,fits w t.1) :
    ((consumeHeader g (polynomial w f) t).1=true ↔ HeaderPass (g.map val) f t) ∧
    (consumeHeader g (polynomial w f) t).2≤headerCost f.length w := by
  let x : Fin n → ZWord := fun _ => ([],[])
  let a := accumulate x (polynomial w f)
  let K := words f.length w+w
  have hs : ∀ s∈polynomial w f,valid s.1 ∧ bounded s.1 w := by
    intro t h; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h; exact (field_spec _ _ (hf s hs)).2
  obtain ⟨_,_,wd,work⟩ := accumulate_spec x _ w (fun _ => Nat.zero_le _) hs
  have len : (CubicRawBitInput.polynomial w f).length=f.length := by simp [CubicRawBitInput.polynomial]
  rw [len] at wd work
  have h (i) : CubicSignedGates.width (headEnv g a.1.2 t.1 t.2 i)≤K := by
    cases i with
    | denominator => exact wd.2.trans (Nat.le_add_right ..)
    | numT => exact ht.1.trans (Nat.le_add_left ..)
    | denT => exact ht.2.trans (Nat.le_add_left ..)
    | _ => exact (hg.2.2.2 _).trans (Nat.le_add_left ..)
  obtain ⟨e,k⟩ := CubicFieldGuardGates.measured _ K h
  have eq : val ∘ headEnv g a.1.2 t.1 t.2=headEnv (g.map val) (CubicClearInput.denom f) (val t.1) (val t.2) := by
    funext i; cases i <;> first | rfl | exact raw_denominator x w f hf
  rw [eq] at e
  exact ⟨e,Nat.add_le_add work k⟩

theorem public_width (g : Chart n ZWord) (w : ℕ) (hg : g.bounded w) (i) : CubicSignedGates.width (publicPin g i)≤B w := by
  have big : w≤B w := by unfold B; omega
  cases i <;> first | exact Nat.zero_le _ | exact (hg.2.2.2 _).trans big | exact (hg.2.2.1 _).trans big

theorem measured (g : Chart n ZWord) (rs : List (RowCode n)) (f : Objective n) (t : Frac)
    (w : ℕ) (v : Fin rs.length → CubicFacetGates.Data ZWord) (cert : Packet (steps w) (B w))
    (two : 2≤w) (hg : g.bounded w) (rows : ∀ j,ready (rs.get j) w) (hv : ∀ j,(v j).bounded w)
    (ht : bounded t w) (hf : ∀ t∈f,fits w t.1) :
    let out := verify g rs (polynomial w f) t w v cert
    let q := g.map val
    (out.1=true ↔ HeaderPass q f t ∧ IdentityPass q f ∧ (∀ j,RowPass q (rs.get j) (v j)) ∧ (normChain g w cert).1=true) ∧
      out.2≤gateBound n rs.length f.length w := by
  obtain ⟨head,hc⟩ := header_spec g f t w hg ht hf
  have hh (i) : CubicSignedGates.width (compareEnv (g.h .a) (g.h .b) (g.h .c) (g.h .gain) (g.h .bias) (g.h .d) (g.h .d) g.off i)≤w := by
    cases i <;> first | apply hg.2.2.2 | apply hg.2.2.1
  obtain ⟨ident,ic⟩ := CubicSampleGates.identity f w two g.anchor g.cols g.off g.matrix _ _ _ _ _ _ hg.1 hg.2.1 hg.2.2.1
    (fun i j => hg.2.2.2 (.m i j)) hh hf
  have ident' : (consumeIdentity g (polynomial w f)).1=true ↔ IdentityPass (g.map val) f := by
    exact iff_of_eq (congrArg (·=true) ident)
  have row (j) := CubicFacetGates.row_spec (rs.get j) (v j) g.anchor g.cols g.off g.matrix (g.h .a) (g.h .b) (g.h .c) w
    (by omega) (rows j) (hv j) hg.1 hg.2.1 hg.2.2.1 (fun i j => hg.2.2.2 (.m i j)) (hg.2.2.2 _) (hg.2.2.2 _) (hg.2.2.2 _)
  obtain ⟨rp,rc⟩ := meet_spec (List.finRange rs.length) _ (CubicFacetGates.rowBudget n w) (fun j _ => (row j).2)
  have row' : (consumeRows g rs v).1=true ↔ ∀ j,RowPass (g.map val) (rs.get j) (v j) := by
    rw [consumeRows,rp]; simp only [List.mem_finRange,forall_const,RowPass,(row _).1]; rfl
  have cost := CubicNormChainPacket.measured (publicPin g) cert (public_width g w hg)
  simp only [List.length_finRange] at rc
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc ic) rc) cost) 3⟩
  simp only [verify,Bool.and_eq_true,head,ident',row',and_assoc]

theorem sound (g : Chart n ZWord) (rs : List (RowCode n)) (f : Objective n) (t : Frac)
    (w : ℕ) (v : Fin rs.length → CubicFacetGates.Data ZWord) (cert : Packet (steps w) (B w))
    (two : 2≤w) (hg : g.bounded w) (rows : ∀ j,ready (rs.get j) w) (hv : ∀ j,(v j).bounded w)
    (ht : bounded t w) (hf : ∀ t∈f,fits w t.1) (pass : (verify g rs (polynomial w f) t w v cert).1=true) :
    ∃ x : Point n,inPoly (rs.map inequality) (rational x) ∧ evaluate f x≤rationalValue t := by
  let q := g.map val
  obtain ⟨head,ident,face,chain⟩ := (measured g rs f t w v cert two hg rows hv ht hf).1.mp pass
  change Header (headEnv q (CubicClearInput.denom f) (val t.1) (val t.2)) at head
  obtain ⟨fld,md,dp,gp,td,size⟩ := head
  obtain ⟨θ,u,u',sig⟩ := field_sound (q.h .a) (q.h .b) (q.h .c) (q.h .k) fld
  have det : Matrix.det q.matrix≠0 := md
  have hit := read_sound (publicPin g) cert (public_width g w hg) det chain
  change ∃ y : Vec,0<(orderNorm (q.h .a) (q.h .b) (q.h .c)).val (q.off+Matrix.mulVec q.matrix y) ∧
    (orderNorm (q.h .a) (q.h .b) (q.h .c)).val (q.off+Matrix.mulVec q.matrix y)≤q.h .ceiling at hit
  obtain ⟨y,yp,yt⟩ := hit
  let P := List.ofFn (fun j => (v j).row.inequality)
  have strict : Faces P u u' := by
    apply (test_faces sig P).mp
    apply List.all_eq_true.mpr; intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr; exact (face j).2
  obtain ⟨z,eq,inside⟩ := return_to_polyhedron sig q.matrix q.off y det P strict yp
  refine ⟨q.anchor+Matrix.mulVec q.cols z,?_,?_⟩
  · intro r hr
    obtain ⟨rr,hm,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
    have good := inside (v j).row.inequality (List.mem_ofFn.mpr ⟨j,rfl⟩)
    have match' := (face j).1
    have eq' := matches_all _ _ _ _ _ _ match' z
    have non : gap (v j).row.inequality (rational (q.off+Matrix.mulVec q.matrix z))≤0 := sub_nonpos.mpr good
    rw [eq'] at non
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right non (by exact_mod_cast match'.1))
  · have valEq := identity_sound f q.anchor q.cols (q.h .a) (q.h .b) (q.h .c) q.matrix q.off (q.h .d) (q.h .gain) (q.h .bias) ident z
    change (q.h .gain*q.h .ceiling+q.h .bias)*val t.2≤q.h .d*(CubicClearInput.denom f:ℤ)*val t.1 at size
    have den : (0:ℚ)<val t.2 := by exact_mod_cast td
    have scale : 0<(q.h .d:ℚ)*CubicClearInput.denom f := mul_pos (by exact_mod_cast dp) (by exact_mod_cast CubicClearInput.denominator_pos f)
    have top : (q.h .gain:ℚ)*q.h .ceiling+q.h .bias≤(q.h .d:ℚ)*CubicClearInput.denom f*rationalValue t := by
      rw [rationalValue,←mul_div_assoc,le_div_iff₀ den]; exact_mod_cast size
    apply (mul_le_mul_iff_of_pos_left scale).mp
    rw [valEq,eq]
    apply le_trans _ top; exact add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast yt) (by exact_mod_cast gp)) _

abbrev FacetBlock (w : ℕ) := CubicFacetGates.Data (Block w)
def facetWords {w} (b : FacetBlock w) : CubicFacetGates.Data ZWord := ⟨read b.s,read b.b,read ∘ b.m⟩
def facetBlock (w : ℕ) (r : CubicFacetSamples.Row) : FacetBlock w := ⟨block w r.scale,block w r.bound,block w ∘ r.coeff⟩
def pureWidth (n L S : ℕ) := L+S+8*(CubicSliceRowBits.sliceWidth n L S+1)+4

abbrev ChartPositions (n : ℕ) := Fin n ⊕ (Fin n × Fin 3) ⊕ Fin 3 ⊕ Fin 11 ⊕ (Fin 3 × Fin 3)
abbrev RowPositions (m : ℕ) := Fin m × Fin 5
abbrev Positions (n m : ℕ) := ChartPositions n ⊕ RowPositions m
def outerBits (n m w : ℕ) := (4*n+23+5*m)*2*w+witnessBits w

def slotIndex : Slot → Fin 11 ⊕ Fin 3 × Fin 3
  | .a => .inl 0 | .b => .inl 1 | .c => .inl 2 | .k => .inl 3 | .d => .inl 4
  | .gain => .inl 5 | .bias => .inl 6 | .ceiling => .inl 7 | .denominator => .inl 8
  | .numT => .inl 9 | .denT => .inl 10 | .m i j => .inr (i,j)
private def slot : Fin 11 ⊕ Fin 3 × Fin 3 → Slot :=
  Sum.elim (![.a,.b,.c,.k,.d,.gain,.bias,.ceiling,.denominator,.numT,.denT]) (fun ij => .m ij.1 ij.2)

def outerChart {n m w} (bits : Positions n m → Block w) : Chart n ZWord :=
  ⟨fun i => read (bits (.inl (.inl i))),fun i j => read (bits (.inl (.inr (.inl (i,j))))),
    fun i => read (bits (.inl (.inr (.inr (.inl i))))),
    fun i => read (bits (.inl (.inr (.inr (.inr (slotIndex i))))))⟩
def outerRow {n m w} (bits : Positions n m → Block w) (j : Fin m) : CubicFacetGates.Data ZWord :=
  ⟨read (bits (.inr (j,0))),read (bits (.inr (j,1))),fun i => read (bits (.inr (j,i.succ.succ)))⟩

def packOuter {n m} (w : ℕ) (g : Chart n ℤ) (rows : Fin m → CubicFacetSamples.Row) : Positions n m → Block w :=
  let fields : ChartPositions n → ℤ := Sum.elim g.anchor (Sum.elim (fun ij => g.cols ij.1 ij.2)
    (Sum.elim g.off (g.h ∘ slot)))
  fun j => block w (Sum.elim fields (fun ij => Fin.cases (rows ij.1).scale (Fin.cases (rows ij.1).bound (rows ij.1).coeff) ij.2) j)

theorem outer_roundtrip {n m} (w : ℕ) (g : Chart n ℤ) (r : Fin m → CubicFacetSamples.Row) :
    outerChart (packOuter w g r)=g.map (encode w) ∧ ∀ j,outerRow (packOuter w g r) j=facetWords (facetBlock w (r j)) := by
  constructor
  · unfold outerChart Chart.map; congr 1; funext i; cases i <;> rfl
  · intro j; rfl

theorem bit_length (n m w : ℕ) :
    Fintype.card (Positions n m)*2*w+Fintype.card (CubicNormChainPacket.Position (steps w))*2*B w=outerBits n m w := by
  rw [fixed_length]; simp [Positions,ChartPositions,RowPositions,outerBits]; ring_nf; simp

def packetVerifier (rs : List (RowCode n)) (ts : List (Term n)) (t : Frac) (w : ℕ)
    (outer : Positions n rs.length → Block w) (cert : Packet (steps w) (B w)) :=
  verify (outerChart outer) rs ts t w (outerRow outer) cert

theorem packet_spec (rs : List (RowCode n)) (f : Objective n) (t : Frac) (w : ℕ) (two : 2≤w)
    (outer : Positions n rs.length → Block w) (cert : Packet (steps w) (B w))
    (rows : ∀ j,ready (rs.get j) w) (ht : bounded t w) (hf : ∀ t∈f,fits w t.1) :
    let z := packetVerifier rs (polynomial w f) t w outer cert
    (z.1=true → ∃ x : Point n,inPoly (rs.map inequality) (rational x) ∧ evaluate f x≤rationalValue t) ∧
      z.2≤gateBound n rs.length f.length w := by
  let g := outerChart outer; let e := outerRow outer
  have hg : g.bounded w := ⟨fun _ => (width_read _).le,fun _ _ => (width_read _).le,
    fun _ => (width_read _).le,fun _ => (width_read _).le⟩
  have hv (j) : (e j).bounded w := ⟨(width_read _).le,(width_read _).le,fun _ => (width_read _).le⟩
  exact ⟨sound g rs f t w e cert two hg rows hv ht hf,(measured g rs f t w e cert two hg rows hv ht hf).2⟩

private theorem narrow {x : ℤ} {s w : ℕ} (h : |x|≤(2:ℤ)^s) (lt : s<w) : x.natAbs<2^w := by
  have small : x.natAbs≤2^s := by exact_mod_cast (show (x.natAbs:ℤ)≤(2:ℤ)^s by simpa using h)
  exact small.trans_lt (Nat.pow_lt_pow_right (by decide) lt)

def Chart.small (g : Chart n ℤ) (S : ℕ) :=
  (∀ i,|g.anchor i|≤(2:ℤ)^S) ∧ (∀ i j,|g.cols i j|≤(2:ℤ)^S) ∧
    (∀ i,|g.off i|≤(2:ℤ)^S) ∧ ∀ i,|g.h i|≤(2:ℤ)^S

theorem chart_encode (g : Chart n ℤ) (S w : ℕ) (sg : g.small S) (lt : S<w) :
    let r := g.map (encode w)
    r.bounded w ∧ r.map val=g := by
  have fit (x : ℤ) (h : |x|≤(2:ℤ)^S) := encode_spec w x (narrow h lt)
  refine ⟨⟨fun i => (fit _ (sg.1 i)).2.le,fun i j => (fit _ (sg.2.1 i j)).2.le,
    fun i => (fit _ (sg.2.2.1 i)).2.le,fun i => (fit _ (sg.2.2.2 i)).2.le⟩,?_⟩
  cases g with | mk p M o a =>
    unfold Chart.map; congr 1
    · exact funext fun i => (fit _ (sg.1 i)).1
    · exact funext fun i => funext fun j => (fit _ (sg.2.1 i j)).1
    · exact funext fun i => (fit _ (sg.2.2.1 i)).1
    · exact funext fun i => (fit _ (sg.2.2.2 i)).1

private theorem norm_complete (g : Chart n ℤ) (S w : ℕ) (h : g.small S) (lt : S<w)
    {θ u v : ℝ} (σ : Signature (g.h .a) (g.h .b) (g.h .c) θ u v) (md : Matrix.det g.matrix≠0)
    (yes : ∃ y : Vec,0<(orderNorm (g.h .a) (g.h .b) (g.h .c)).val (g.off+Matrix.mulVec g.matrix y) ∧
      (orderNorm (g.h .a) (g.h .b) (g.h .c)).val (g.off+Matrix.mulVec g.matrix y)≤g.h .ceiling) :
    ∃ pkt : Packet (steps w) (B w),(normChain (g.map (encode w)) w pkt).1=true := by
  have expand (a : ℤ) (ha : |a|≤(2:ℤ)^S) := ha.trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) lt.le)
  obtain ⟨pkt,ok,_⟩ := (CubicNormChainPacket.exact σ g.matrix g.off md w (expand _ (h.2.2.2 _)) (expand _ (h.2.2.2 _))
    (expand _ (h.2.2.2 _)) (fun i j => expand _ (h.2.2.2 (.m i j))) (fun i => expand _ (h.2.2.1 i)) _ (expand _ (h.2.2.2 _))).mp yes
  let g' := g.map (encode w); let base := pin (g.h .a) (g.h .b) (g.h .c) g.matrix g.off (g.h .ceiling)
  have fw : S<B w := by unfold B; omega
  have cap (j) : |base j|≤(2:ℤ)^S := by
    cases j <;> first | exact h.2.2.2 _ | exact h.2.2.1 _ | exact abs_zero.le.trans (by positivity)
  have hb (j) := encode_spec (B w) (base j) (narrow (cap j) fw)
  have orig (j) : val (publicPin g' j)=base j := by
    cases j <;> first | rfl | exact (encode_spec w _ (narrow (h.2.2.2 _) lt)).1 | exact (encode_spec w _ (narrow (h.2.2.1 _) lt)).1
  have pc := program_congr (publicPin g') (encode (B w) ∘ base) pkt (public_width g' w (chart_encode g S w h lt).1)
    (fun j => (hb j).2.le) (fun j => (orig j).trans (hb j).1.symm)
  exact ⟨pkt,pc.trans ok⟩

def raw (P : List (Inequality n)) (f : Objective n) (t : ℚ) (w : ℕ)
    (bits : Positions n (P.map (CubicRawBitInput.row w)).length → Block w) (c : Packet (steps w) (B w)) :=
  packetVerifier (P.map (CubicRawBitInput.row w)) (CubicRawBitInput.polynomial w f) (field w t) w bits c

theorem raw_spec (P : List (Inequality n)) (f : Objective n) (t : ℚ) (w : ℕ)
    (hw : CubicRawWitnessBudget.inputBits P f t≤w) (two : 2≤w)
    (bits : Positions n (P.map (CubicRawBitInput.row w)).length → Block w) (c : Packet (steps w) (B w)) :
    ((raw P f t w bits c).1=true → ∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t) ∧
      (raw P f t w bits c).2≤gateBound n P.length f.length w := by
  obtain ⟨hf,hrs,ht⟩ := CubicRawWitnessBudget.fields P f t w hw
  let rs := P.map (CubicRawBitInput.row w)
  have rj (j : Fin rs.length) : ∃ r∈P,CubicRawBitInput.row w r=rs.get j := List.mem_map.mp (List.get_mem _ _)
  have good (j) : ready (rs.get j) w := by
    obtain ⟨r,hr,eq⟩ := rj j; rw [←eq]; exact (CubicRawBitInput.row_spec w _ (hrs _ hr)).2
  have eq : rs.map inequality=P := by
    change (P.map _).map _=P
    rw [List.map_map]; exact List.map_congr_left (fun r hr => (CubicRawBitInput.row_spec w r (hrs r hr)).1) |>.trans (List.map_id _)
  have h := packet_spec rs f (field w t) w two bits c good (field_spec w t ht).2.2 hf
  simpa only [raw,rs,List.length_map,eq,(field_spec w t ht).1] using h

theorem complete (P : List (Inequality n)) (f : Objective n) (t : ℚ) (g : Chart n ℤ) (S : ℕ) (sg : g.small S)
    {θ u v : ℝ} (σ : Signature (g.h .a) (g.h .b) (g.h .c) θ u v)
    (fld : fieldTest (g.h .a) (g.h .b) (g.h .c) (g.h .k)=true) (md : Matrix.det g.matrix≠0)
    (dp : 0<g.h .d) (gn : 0≤g.h .gain)
    (level : (g.h .gain:ℚ)*(g.h .ceiling:ℚ)+(g.h .bias:ℚ)≤(g.h .d:ℚ)*CubicClearInput.denom f*t)
    (id : IdentityPass g f) (faces : Faces (sliceRows g.matrix g.off g.anchor g.cols P) u v)
    (yes : ∃ y : Vec,0<(orderNorm (g.h .a) (g.h .b) (g.h .c)).val (g.off+Matrix.mulVec g.matrix y) ∧
      (orderNorm (g.h .a) (g.h .b) (g.h .c)).val (g.off+Matrix.mulVec g.matrix y)≤g.h .ceiling) :
    let W := pureWidth n (CubicRawWitnessBudget.inputBits P f t) S
    ∃ (bits : Positions n (P.map (CubicRawBitInput.row W)).length → Block W) (cert : Packet (steps W) (B W)),
      (raw P f t W bits cert).1=true ∧ (raw P f t W bits cert).2≤gateBound n P.length f.length W := by
  let L := CubicRawWitnessBudget.inputBits P f t
  let s := CubicSliceRowBits.sliceWidth n L S
  let W := pureWidth n L S
  let cutoff := 8*(s+1)
  have sw : S<W := by dsimp [W,pureWidth]; omega
  have lw : L≤W := by dsimp [W,pureWidth]; omega
  have cw : cutoff<W := by dsimp [W,pureWidth,cutoff,s]; omega
  have two : 2≤W := by dsimp [W,pureWidth]; omega
  obtain ⟨hf,hrs,ht⟩ := CubicRawWitnessBudget.fields P f t W lw
  let rs := P.map (CubicRawBitInput.row W)
  let R := fun j : Fin rs.length => inequality (rs.get j)
  have orig (j : Fin rs.length) : R j∈P ∧ ready (rs.get j) W := by
    obtain ⟨a,mem,eq⟩ : ∃ a∈P,CubicRawBitInput.row W a=rs.get j := List.mem_map.mp (List.get_mem _ _)
    obtain ⟨re,ok⟩ := CubicRawBitInput.row_spec W a (hrs a mem)
    simpa only [R,←eq,re] using And.intro mem ok
  let Q := fun j : Fin rs.length => singleRow g.matrix g.off g.anchor g.cols (R j)
  have mem (j) : Q j∈sliceRows g.matrix g.off g.anchor g.cols P :=
    List.mem_map_of_mem (f:=preRow (backward g.matrix) (-((backward g.matrix).mulVec (rational g.off))))
      (List.mem_map_of_mem (f:=preRow (Matrix.map g.cols (Int.castRingHom ℚ)) (rational g.anchor)) (orig j).1)
  have small := CubicSliceRowBits.slice_width P g.anchor g.cols g.matrix g.off md S L (CubicSliceRowBits.raw_rows P f t)
    sg.1 sg.2.1 (fun i j => sg.2.2.2 (.m i j)) sg.2.2.1
  have rows (j : Fin rs.length) := CubicFacetSamples.witness (R j) g.anchor g.cols g.matrix g.off md u v s (small _ (mem j)) (faces _ (mem j))
  choose rr rm strict size using rows
  let bits := packOuter W g rr
  obtain ⟨gc,dc⟩ := outer_roundtrip W g rr
  have gf := chart_encode g S W sg sw
  have dec (j) : (outerRow bits j).row=rr j := by
    rw [show outerRow bits j=_ from dc j]
    have es (x : ℤ) (h : |x|≤(2:ℤ)^cutoff) := (encode_spec W x (narrow h cw)).1
    unfold CubicFacetGates.Data.row
    change CubicFacetSamples.Row.mk (val (encode W (rr j).scale)) (fun i => val (encode W ((rr j).coeff i))) (val (encode W (rr j).bound))=_
    rw [es _ (size j).1,es _ (size j).2.1,show (fun i => val (encode W ((rr j).coeff i)))=(rr j).coeff from funext fun i => es _ ((size j).2.2 i)]
  have ms (j) : RowPass g (rs.get j) (outerRow bits j) := by
    unfold RowPass; rw [dec]
    refine ⟨rm j,?_⟩
    have H : Faces [(rr j).inequality] u v := by simpa [Faces,Strict] using strict j
    have f := (test_faces σ _).mpr H
    simpa using f
  obtain ⟨cert,passing⟩ := norm_complete g S W sg sw σ md yes
  have gs : outerChart bits=g.map (encode W) := gc
  have readEq : (outerChart bits).map val=g := by rw [gs]; exact gf.2
  have hb : (outerChart bits).bounded W := by rw [gs]; exact gf.1
  have fb (j) : (outerRow bits j).bounded W := ⟨(width_read _).le,(width_read _).le,fun _ => (width_read _).le⟩
  have h := measured (outerChart bits) rs f (field W t) W (outerRow bits) cert two hb (fun j => (orig j).2) fb (field_spec W _ ht).2.2 hf
  have hh : HeaderPass g f (field W t) := by
    have num := (encode_spec W t.num ht.1).1; have den := (encode_spec W (t.den:ℤ) (by simpa using ht.2)).1
    have rat := level
    rw [←t.num_div_den,←mul_div_assoc,le_div_iff₀ (by exact_mod_cast t.den_pos : (0:ℚ)<t.den)] at rat
    refine ⟨fld,md,dp,gn,?_,?_⟩
    · change 0<val (encode W (t.den:ℤ)); rw [den]; exact_mod_cast t.den_pos
    · change _*val (encode W (t.den:ℤ))≤_*val (encode W t.num); rw [den,num]; exact_mod_cast rat
  refine ⟨bits,cert,h.1.mpr ?_,by simpa only [raw,packetVerifier,rs,List.length_map] using h.2⟩
  rw [readEq]; exact ⟨hh,id,ms,by rw [gs]; exact passing⟩

end CubicBinaryNormSlice
