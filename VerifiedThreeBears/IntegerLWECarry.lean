import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Integer versus polynomial carry at limb radix `R_limb = 2 ^ 10` for ThreeBears.
Polynomial addition of constant limbs leaves the `X` coefficient at `0`. The same
integers in radix `1024` overflow limb 0 and inject carry `+1` into limb 1.
-/

namespace VerifiedThreeBears.IntegerLWECarry

/-- Limb radix `2 ^ 10`. -/
def R_limb : ℤ := 1024

/-- Half-width of one balanced limb. -/
def half_limb : ℤ := 512

theorem R_limb_eq_two_half : R_limb = 2 * half_limb := by
  unfold R_limb half_limb
  norm_num

/-- Limb 1 is `0` in the polynomial sum, and `1` after the integer carry. -/
theorem limb_carry_contamination_witness :
    R_limb = 1024 ∧
      ((600 : ℤ) + 0) + (600 + 0) = 1200 ∧
      (0 : ℤ) + 0 = 0 ∧
      (600 + 600) / R_limb = 1 ∧
      (600 + 600) = R_limb * 1 + 176 ∧
      (1 : ℤ) ≠ 0 := by
  unfold R_limb
  norm_num

/-- `x = R_limb * ((x + half) / R_limb) + limb_centered` with
`-half ≤ limb_centered < half`, for `R_limb = 2 * half > 0`. -/
theorem centered_limb_carry_decomp (R_limb half x : ℤ)
    (hR : 0 < R_limb) (hhalf : R_limb = 2 * half) :
    x = R_limb * ((x + half) / R_limb) + (x - R_limb * ((x + half) / R_limb)) ∧
      -half ≤ x - R_limb * ((x + half) / R_limb) ∧
      x - R_limb * ((x + half) / R_limb) < half := by
  have hsplit := Int.mul_ediv_add_emod (x + half) R_limb
  have hr0 : 0 ≤ (x + half) % R_limb := Int.emod_nonneg (x + half) (ne_of_gt hR)
  have hr1 : (x + half) % R_limb < R_limb := Int.emod_lt_of_pos (x + half) hR
  have hlimb : x - R_limb * ((x + half) / R_limb) = (x + half) % R_limb - half := by
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Balanced representatives are unique. -/
theorem centered_limb_carry_unique
    (R_limb half x carry₁ carry₂ limb₁ limb₂ : ℤ)
    (hR : 0 < R_limb) (hhalf : R_limb = 2 * half)
    (h₁ : x = R_limb * carry₁ + limb₁) (h₂ : x = R_limb * carry₂ + limb₂)
    (blo₁ : -half ≤ limb₁) (bhi₁ : limb₁ < half)
    (blo₂ : -half ≤ limb₂) (bhi₂ : limb₂ < half) :
    carry₁ = carry₂ ∧ limb₁ = limb₂ := by
  have hdiff : limb₂ - limb₁ = R_limb * (carry₁ - carry₂) := by linarith
  have hlo : -(R_limb - 1) ≤ limb₂ - limb₁ := by omega
  have hhi : limb₂ - limb₁ ≤ R_limb - 1 := by omega
  have hB : ((R_limb - 1).natAbs : ℤ) = R_limb - 1 := Int.natAbs_of_nonneg (by omega)
  have hspan : (limb₂ - limb₁).natAbs ≤ (R_limb - 1).natAbs := by
    by_cases hsign : 0 ≤ limb₂ - limb₁
    · have hL : ((limb₂ - limb₁).natAbs : ℤ) = limb₂ - limb₁ := Int.natAbs_of_nonneg hsign
      exact Int.ofNat_le.mp (by omega)
    · have hsign' : limb₂ - limb₁ ≤ 0 := by omega
      have hL : ((limb₂ - limb₁).natAbs : ℤ) = -(limb₂ - limb₁) :=
        Int.ofNat_natAbs_of_nonpos hsign'
      exact Int.ofNat_le.mp (by omega)
  have hlt : (limb₂ - limb₁).natAbs < R_limb.natAbs :=
    Nat.lt_of_le_of_lt hspan (Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega))
  have hzero : limb₂ - limb₁ = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨carry₁ - carry₂, hdiff⟩ hlt
  have hmul0 : R_limb * (carry₁ - carry₂) = 0 := by rw [← hdiff, hzero]
  have hc : carry₁ = carry₂ := by
    have hdisj : R_limb = 0 ∨ carry₁ - carry₂ = 0 := Int.mul_eq_zero.mp hmul0
    omega
  have hl : limb₁ = limb₂ := by omega
  exact ⟨hc, hl⟩

/-- One centered step on a limb inside `[-R_limb, R_limb)` has carry in `{-1, 0, 1}`. -/
theorem single_step_carry_bounded (s : ℤ)
    (hs0 : -R_limb ≤ s) (hs1 : s < R_limb) (hR : R_limb = 1024) :
    -1 ≤ (s + 512) / 1024 ∧ (s + 512) / 1024 ≤ 1 ∧
      (s + 512) / 1024 ∈ ({-1, 0, 1} : Set ℤ) := by
  have hs0' : -(1024 : ℤ) ≤ s := by simpa [hR] using hs0
  have hs1' : s < (1024 : ℤ) := by simpa [hR] using hs1
  have hpos : (0 : ℤ) < 1024 := by decide
  have hlo : (-512 : ℤ) ≤ s + 512 := by linarith
  have hhi : s + 512 ≤ 1535 := by linarith
  have hdivLo : (-512 : ℤ) / 1024 = -1 := by norm_num
  have hdivHi : (1535 : ℤ) / 1024 = 1 := by norm_num
  have hqlo := Int.ediv_le_ediv hpos hlo
  have hqhi := Int.ediv_le_ediv hpos hhi
  have hb1 : -1 ≤ (s + 512) / 1024 := by simpa [hdivLo] using hqlo
  have hb2 : (s + 512) / 1024 ≤ 1 := by simpa [hdivHi] using hqhi
  refine ⟨hb1, hb2, ?_⟩
  rcases (by omega : (s + 512) / 1024 = -1 ∨ (s + 512) / 1024 = 0 ∨
      (s + 512) / 1024 = 1) with h | h | h
  · simp [h, Set.mem_insert_iff, Set.mem_singleton_iff]
  · simp [h, Set.mem_insert_iff, Set.mem_singleton_iff]
  · simp [h, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Exact mask cancellation for integer-module LWE over `ℤ`. -/
theorem imlwe_shared_diff_identity (a s_A e_A s_B e_B : ℤ) :
    (a * s_A + e_A) * s_B - (a * s_B + e_B) * s_A = e_A * s_B - e_B * s_A := by
  ring

/-- The cancellation survives reduction modulo any `N`, before low-limb truncation. -/
theorem imlwe_shared_diff_mod (a s_A e_A s_B e_B N : ℤ) :
    ((a * s_A + e_A) * s_B - (a * s_B + e_B) * s_A) % N =
      (e_A * s_B - e_B * s_A) % N := by
  rw [imlwe_shared_diff_identity]

/-- The shared difference does not depend on the public mask. -/
theorem imlwe_independent_of_mask (a a' s_A e_A s_B e_B : ℤ) :
    (a * s_A + e_A) * s_B - (a * s_B + e_B) * s_A =
      (a' * s_A + e_A) * s_B - (a' * s_B + e_B) * s_A := by
  rw [imlwe_shared_diff_identity, imlwe_shared_diff_identity]

end VerifiedThreeBears.IntegerLWECarry
