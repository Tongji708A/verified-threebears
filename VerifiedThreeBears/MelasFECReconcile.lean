import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Quarter-window reconciliation on `2 ^ 10` limbs, and the Melas FEC sphere.
`|err| < 256` puts bit `0` (`x = 0`) in `(-256, 256)` and bit `1` (`x = 512`)
in `(256, 768)`. Distance `5` uniquely decodes Hamming weight `≤ 2` on the
`256 + 18` bit Melas block; weight `3` can prefer a wrong codeword.
-/

namespace VerifiedThreeBears.MelasFECReconcile

/-- Limb radix `2 ^ 10`. -/
def R_limb : ℤ := 1024

/-- Quarter of a limb: half-width of one reconciliation window. -/
def quarter : ℤ := 256

/-- Sent limbs for reconciliation bits `0` and `1`. -/
def xBit0 : ℤ := 0
def xBit1 : ℤ := 512

/-- Payload, Melas parity, and encoded length `256 + 18`. -/
def payloadBits : ℕ := 256
def fecBits : ℕ := 18
def blockBits : ℕ := payloadBits + fecBits

/-- Minimum distance and unique-decoding radius `⌊(dMin - 1) / 2⌋`. -/
def dMin : ℤ := 5
def radius : ℤ := 2

theorem quarter_splits_limb :
    R_limb = 1024 ∧ quarter = 256 ∧ R_limb = 4 * quarter ∧ xBit1 = 2 * quarter := by
  unfold R_limb quarter xBit1
  norm_num

/-- `(natAbs err) < bound` is the open interval `(-bound, bound)`. -/
theorem natAbs_lt_iff (err bound : ℤ) (hb : 0 < bound) :
    (err.natAbs : ℤ) < bound ↔ -bound < err ∧ err < bound := by
  constructor
  · intro h
    rcases Int.natAbs_eq err with hpos | hneg
    · constructor <;> omega
    · constructor <;> omega
  · intro h
    rcases Int.natAbs_eq err with hpos | hneg
    · omega
    · omega

/-- Bit `0` and bit `1` occupy disjoint open quarters when `|err| < 256`. -/
theorem threebears_quarter_limb_rec (err : ℤ) (herr : (err.natAbs : ℤ) < quarter) :
    -256 < xBit0 + err ∧ xBit0 + err < 256 ∧
      256 < xBit1 + err ∧ xBit1 + err < 768 ∧
      ∀ z : ℤ, ¬ (-256 < z ∧ z < 256 ∧ 256 < z ∧ z < 768) := by
  have hq : (0 : ℤ) < quarter := by unfold quarter; norm_num
  have hinter := (natAbs_lt_iff err quarter hq).mp herr
  have hnum : quarter = 256 ∧ xBit0 = 0 ∧ xBit1 = 512 := by
    unfold quarter xBit0 xBit1
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · intro z hz
    omega

theorem block_length_eq : blockBits = 274 := by
  unfold blockBits payloadBits fecBits
  decide

/-- Patterns of Hamming weight at most `2` on a block of length `n`. -/
def sphereLe2 (n : ℕ) : ℕ := 1 + n + n * (n - 1) / 2

/-- `1 + 274 + C(274, 2) = 37676`, over `37000` times the `0`-error sphere. -/
theorem melas_two_error_sphere_size :
    blockBits = 274 ∧
      1 + 274 + 274 * 273 / 2 = 37676 ∧
      sphereLe2 blockBits = 37676 ∧
      37676 > 37000 * 1 := by
  have hlen : blockBits = 274 := block_length_eq
  have hcount : 1 + 274 + 274 * 273 / 2 = 37676 := by decide
  have hsphere : sphereLe2 blockBits = 37676 := by
    unfold sphereLe2
    rw [hlen]
  have hgain : 37676 > 37000 * 1 := by decide
  exact ⟨hlen, hcount, hsphere, hgain⟩

/-- Distance `≥ 5` and a ball of radius `2` meet in at most one codeword. -/
theorem fec_distance_five_corrects_two
    (d : ℤ → ℤ → ℤ) (y c1 c2 : ℤ)
    (htri : d y c1 + d y c2 ≥ d c1 c2)
    (hsep : d c1 c2 ≥ dMin)
    (hnear : d y c1 ≤ radius) :
    d y c2 ≥ 3 ∧ (3 : ℤ) > radius ∧ d y c2 > radius := by
  have hrad : radius = 2 ∧ dMin = 5 := by
    unfold radius dMin
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Weight `3` meets the minimum distance together with a radius-`2` rival. -/
theorem three_bit_flip_exceeds_radius_witness :
    ∃ d_err1 d_err2 : ℤ,
      d_err1 = 3 ∧ d_err2 = 2 ∧
        d_err1 + d_err2 = dMin ∧
        d_err2 ≤ radius ∧ radius < d_err1 := by
  refine ⟨3, 2, rfl, rfl, ?_, ?_, ?_⟩
  · unfold dMin
    norm_num
  · unfold radius
    norm_num
  · unfold radius
    norm_num

end VerifiedThreeBears.MelasFECReconcile
