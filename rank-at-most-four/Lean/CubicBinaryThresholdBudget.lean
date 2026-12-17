import CubicRankFourShortWitness
import CubicExactRankThreshold
namespace CubicBinaryThresholdBudget
open CubicPolyhedra CubicRawWitnessBudget CubicRawNormResidual CubicSignedNormThreshold
open CubicNormChainPacket CubicBinaryNormSlice CubicNormChainBudget CubicRationalBitChecks CubicBitThreshold
open CubicBalancedGenerators CubicShortCertificates

def width (L : ℕ) := (L+2)+cellCap L+pointWidth L (packetCap L)+packetCap L
def storage (L : ℕ) := let U := width L; U+2+2*(L+4)*U+outerBits (L+4) L U
def work (L : ℕ) := let U := width L; 10*(U+L+2)+(L+6)*localBudget (L+6) U+gateBound (L+4) L L U

theorem width_spec (L : ℕ) : L+2≤width L ∧ cellCap L≤width L ∧
    pointWidth L (packetCap L)≤width L ∧ packetCap L≤width L := by unfold width; omega

theorem norm_mono {n m l w N M K W : ℕ} (hn : n≤N) (hm : m≤M) (hl : l≤K) (hw : w≤W) :
    gateBound n m l w ≤ gateBound N M K W ∧ outerBits n m w≤outerBits N M W := by
  simp only [gateBound,headerCost,CubicSampleGates.sampleBudget,CubicFacetGates.rowBudget,CubicFacetGates.nodeBudget,
    gateBudget,outerBits,CubicNormChainBudget.witnessBits,words,budget,B,fieldWidth,transportWidth,CubicBalancedGenerators.width,steps]
  constructor <;> gcongr

end CubicBinaryThresholdBudget
