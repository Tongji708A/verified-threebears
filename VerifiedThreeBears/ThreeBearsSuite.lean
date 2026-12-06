import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Concrete parameter invariants for ThreeBears (Hamburg, ePrint 2017/602).

A ring element is `312` digits in base `2^10` (`3120` bits, `390` bytes).
The public key is a `32`-byte matrix seed plus `d` elements. BabyBear,
MamaBear, and PapaBear use ranks `d = 2`, `3`, and `4`. Each Solinas limb
holds `156` digits (`1560` bits). The LWE sub-dimension is `d * 312`.
-/

namespace VerifiedThreeBears.ThreeBearsSuite

/-- Number of base-`2^10` digits in one ring element. -/
def digitCount : Nat := 312

/-- Bit width of one base-`2^10` digit. -/
def digitBits : Nat := 10

/-- Byte length of the public matrix seed. -/
def matrixSeedBytes : Nat := 32

/-- BabyBear module rank. -/
def babyBearRank : Nat := 2

/-- MamaBear module rank. -/
def mamaBearRank : Nat := 3

/-- PapaBear module rank. -/
def papaBearRank : Nat := 4

/-- Bit length of one integer ring element: `digitCount * digitBits`. -/
def ringElementBits : Nat := digitCount * digitBits

/-- Byte length of one integer ring element. -/
def ringElementBytes : Nat := ringElementBits / 8

/-- Public-key length for module rank `d`: seed plus `d` ring elements. -/
def pkBytes (d : Nat) : Nat := matrixSeedBytes + d * ringElementBytes

/-- Half-digit count of one Solinas limb. -/
def solinasLimbDigits : Nat := digitCount / 2

/-- Bit length of one Solinas limb. -/
def solinasLimbBits : Nat := solinasLimbDigits * digitBits

/-- Total LWE sub-dimension at module rank `d`. -/
def lweSubDimension (d : Nat) : Nat := d * digitCount

/-- `312 * 10 = 3120` bits, and those bits pack into `3120 / 8 = 390` bytes. -/
theorem threebears_ring_element_bytes :
    digitCount * digitBits = 3120 ∧ 3120 / 8 = 390 := by
  decide

/-- The packed byte length agrees with the named `ringElementBytes` constant. -/
theorem ring_element_bytes_eq : ringElementBytes = 390 := by
  unfold ringElementBytes ringElementBits digitCount digitBits
  decide

/-- The bit length is a multiple of eight, so the byte count is exact. -/
theorem ring_element_bits_divisible_by_eight :
    ringElementBits = 8 * ringElementBytes := by
  unfold ringElementBits ringElementBytes digitCount digitBits
  decide

/-- Public keys are `32 + d * 390` bytes:
BabyBear `812`, MamaBear `1202`, PapaBear `1592`. -/
theorem threebears_pk_sizes :
    matrixSeedBytes + babyBearRank * (3120 / 8) = 812 ∧
      matrixSeedBytes + mamaBearRank * (3120 / 8) = 1202 ∧
        matrixSeedBytes + papaBearRank * (3120 / 8) = 1592 := by
  decide

/-- The same sizes, written through `pkBytes`. -/
theorem pk_bytes_concrete :
    pkBytes babyBearRank = 812 ∧
      pkBytes mamaBearRank = 1202 ∧
        pkBytes papaBearRank = 1592 := by
  unfold pkBytes ringElementBytes ringElementBits
    matrixSeedBytes babyBearRank mamaBearRank papaBearRank digitCount digitBits
  decide

/-- Each higher rank adds exactly one ring element to the public key. -/
theorem pk_bytes_step (d : Nat) :
    pkBytes (d + 1) = pkBytes d + ringElementBytes := by
  unfold pkBytes
  rw [Nat.succ_mul, Nat.add_assoc]

/-- Solinas split: `312 / 2 = 156` digits and `156 * 10 = 1560` bits. -/
theorem threebears_solinas_split_limb :
    digitCount / 2 = 156 ∧ 156 * digitBits = 1560 := by
  decide

/-- Both Solinas limbs together recover the full ring-element bit length. -/
theorem solinas_limbs_cover_element :
    solinasLimbBits + solinasLimbBits = ringElementBits := by
  unfold solinasLimbBits solinasLimbDigits ringElementBits digitCount digitBits
  decide

/-- Rank raises the LWE sub-dimension: `624 < 936 < 1248`. -/
theorem threebears_security_rank_monotone :
    babyBearRank * digitCount < mamaBearRank * digitCount ∧
      mamaBearRank * digitCount < papaBearRank * digitCount := by
  decide

/-- Concrete sub-dimensions at the three standardized ranks. -/
theorem lwe_subdimension_concrete :
    lweSubDimension babyBearRank = 624 ∧
      lweSubDimension mamaBearRank = 936 ∧
        lweSubDimension papaBearRank = 1248 := by
  unfold lweSubDimension babyBearRank mamaBearRank papaBearRank digitCount
  decide

end VerifiedThreeBears.ThreeBearsSuite
