import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Golden-ratio Solinas arithmetic for ThreeBears (Hamburg, ePrint 2017/602).

ThreeBears reduces a two-limb integer `a0 + B * a1` modulo the golden Solinas
prime shape `goldenMod B = B^2 - B - 1`, with the concrete base
`B = 2^1560 = (2^10)^156`. The relation `B^2 ≡ B + 1` lets one Karatsuba
product supply the upper limb of a product, using three half-size multiplications.
-/

namespace VerifiedThreeBears.GoldenSolinasRing

/-- Golden-ratio Solinas modulus `B^2 - B - 1`. -/
def goldenMod (B : ℤ) : ℤ :=
  B ^ 2 - B - 1

/-- The linear residue of `B^2`: `B^2 = (B + 1) + goldenMod B`. -/
theorem golden_square_split (B : ℤ) :
    B ^ 2 = (B + 1) + goldenMod B * 1 := by
  unfold goldenMod
  ring

/-- `B^2 ≡ B + 1` modulo `goldenMod B`. -/
theorem golden_square_congruence (B : ℤ) :
    (B ^ 2) % goldenMod B = (B + 1) % goldenMod B := by
  rw [golden_square_split B]
  exact Int.add_mul_emod_self_left (B + 1) (goldenMod B) 1

/-- Expanding the schoolbook product and replacing `B^2` by `B + 1` changes the
value by exactly one multiple of the modulus: the coefficient is `a1 * b1`. -/
theorem karatsuba_product_diff (a0 a1 b0 b1 B : ℤ) :
    (a0 + B * a1) * (b0 + B * b1) =
      ((a0 * b0 + a1 * b1) + B * (a0 * b1 + a1 * b0 + a1 * b1))
        + goldenMod B * (a1 * b1) := by
  unfold goldenMod
  ring

/-- Two-limb multiplication modulo `goldenMod B`.
The right-hand side is the reduced digit polynomial
`(a0*b0 + a1*b1) + B * (a0*b1 + a1*b0 + a1*b1)`. -/
theorem golden_karatsuba_mul_congruence (a0 a1 b0 b1 B : ℤ) :
    ((a0 + B * a1) * (b0 + B * b1)) % goldenMod B =
      ((a0 * b0 + a1 * b1) + B * (a0 * b1 + a1 * b0 + a1 * b1)) % goldenMod B := by
  rw [karatsuba_product_diff a0 a1 b0 b1 B]
  exact Int.add_mul_emod_self_left
    ((a0 * b0 + a1 * b1) + B * (a0 * b1 + a1 * b0 + a1 * b1))
    (goldenMod B) (a1 * b1)

/-- One extra half-size product rebuilds the golden upper limb:
`(a0 + a1) * (b0 + b1) - a0 * b0 = a0*b1 + a1*b0 + a1*b1`. -/
theorem karatsuba_cross (a0 a1 b0 b1 : ℤ) :
    (a0 + a1) * (b0 + b1) - a0 * b0 = a0 * b1 + a1 * b0 + a1 * b1 := by
  ring

/-- Karatsuba form of the reduced product. Only three half-size multiplications
appear: `a0*b0`, `a1*b1`, and `(a0 + a1)*(b0 + b1)`. -/
theorem karatsuba_three_mul_identity (a0 a1 b0 b1 B : ℤ) :
    (a0 * b0 + a1 * b1) + B * ((a0 + a1) * (b0 + b1) - a0 * b0) =
      (a0 * b0 + a1 * b1) + B * (a0 * b1 + a1 * b0 + a1 * b1) := by
  rw [karatsuba_cross a0 a1 b0 b1]

/-- The three-multiplication expression is congruent to the schoolbook product. -/
theorem golden_karatsuba_three_mul_congruence (a0 a1 b0 b1 B : ℤ) :
    ((a0 + B * a1) * (b0 + B * b1)) % goldenMod B =
      ((a0 * b0 + a1 * b1) + B * ((a0 + a1) * (b0 + b1) - a0 * b0)) % goldenMod B := by
  rw [karatsuba_three_mul_identity a0 a1 b0 b1 B]
  exact golden_karatsuba_mul_congruence a0 a1 b0 b1 B

/-- Sign-flipped linear residue `1 - B`, which is what `B^2` reduces to under
the opposite Solinas shape `B^2 + B - 1` (a cyclotomic-style sign error). -/
def cyclotomicSignFlip (B : ℤ) : ℤ :=
  -B + 1

/-- At `B = 10` the golden modulus is `89`, and `B^2` reduces to `11`.
The sign-flipped residue `1 - B = -9` reduces to `80`, which is different. -/
theorem sign_error_cyclotomic_vs_golden_witness :
    goldenMod 10 = 89 ∧
      (10 ^ 2) % goldenMod 10 = 11 ∧
        cyclotomicSignFlip 10 % goldenMod 10 = 80 ∧
          (10 ^ 2) % goldenMod 10 ≠ cyclotomicSignFlip 10 % goldenMod 10 := by
  have hmod : goldenMod 10 = 89 := by
    unfold goldenMod
    norm_num
  have hflip : cyclotomicSignFlip 10 = -9 := by
    unfold cyclotomicSignFlip
    norm_num
  refine ⟨hmod, ?_, ?_, ?_⟩
  · rw [hmod]; norm_num
  · rw [hmod, hflip]; norm_num
  · rw [hmod, hflip]; norm_num

end VerifiedThreeBears.GoldenSolinasRing
