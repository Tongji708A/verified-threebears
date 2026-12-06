# Verified ThreeBears Generalized-Mersenne Integer-LWE KEM in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-threebears/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-threebears/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *ThreeBears: A Post-Quantum Public-Key Cryptosystem* by Mike Hamburg ([IACR ePrint 2017/602](https://eprint.iacr.org/2017/602)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **ThreeBears** (33 machine-checked declarations across 4 modules, kernel trust level 0):

- **Golden-Ratio Solinas Modulus (`GoldenSolinasRing.lean`)**: Formalizes `N(x, m) = x^{2m} - x^m - 1` (`x^{2m} ≡ x^m + 1 (mod N)`), proving exact Karatsuba-friendly wrap-around `(A_0 + x^m A_1)(B_0 + x^m B_1) ≡ (A_0 B_0 + A_1 B_1) + x^m (A_0 B_1 + A_1 B_0 + A_1 B_1) (mod N)`!
- **Integer Carry Propagation (`IntegerLWECarry.lean`)**: Formalizes how limb overflow `≥ 2^{10}` propagates a `+1` carry into limb `i + 1` in `ℤ / Nℤ` (unlike polynomial Ring-LWE!) and bounds maximum carry perturbation.
- **Reconciliation & Melas FEC Margin (`MelasFECReconcile.lean`)**: Proves bit-extraction correctness within quarter-limb windows and shows how correcting `≤ 2` bit flips expands tolerable failure patterns from `0` errors to `1 + n + n(n-1)/2` patterns!
- **BabyBear / MamaBear / PapaBear Suite (`ThreeBearsSuite.lean`)**: Verifies `312 × 10 = 3120`-bit (`390`-byte) ring elements and module dimensions `d ∈ {2, 3, 4}`.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| ThreeBears's golden-ratio trinomial `x^{2m} - x^m - 1` (`x = 2^{10}, m = 156`) reducing integer multiplication to Karatsuba! | `golden_square_split`, `golden_square_congruence`, `karatsuba_product_diff`, `golden_karatsuba_mul_congruence`, `karatsuba_cross`, `karatsuba_three_mul_identity`, `golden_karatsuba_three_mul_congruence`, `sign_error_cyclotomic_vs_golden_witness` | [`GoldenSolinasRing.lean`](VerifiedThreeBears/GoldenSolinasRing.lean) |
| Clarifying the fundamental non-ring carry difference between Integer-MLWE (`ℤ / Nℤ`) and Polynomial Ring-LWE (`ℤ_q[X]/(X^d - X^{d/2} - 1)`) | `R_limb_eq_two_half`, `limb_carry_contamination_witness`, `centered_limb_carry_decomp`, `centered_limb_carry_unique`, `single_step_carry_bounded`, `imlwe_shared_diff_identity`, `imlwe_shared_diff_mod`, `imlwe_independent_of_mask` | [`IntegerLWECarry.lean`](VerifiedThreeBears/IntegerLWECarry.lean) |
| 2-bit/multi-bit reconciliation window margins combined with 2-error-correcting Melas FEC | `quarter_splits_limb`, `natAbs_lt_iff`, `threebears_quarter_limb_rec`, `block_length_eq`, `melas_two_error_sphere_size`, `fec_distance_five_corrects_two`, `three_bit_flip_exceeds_radius_witness` | [`MelasFECReconcile.lean`](VerifiedThreeBears/MelasFECReconcile.lean) |
| BabyBear (`d=2`), MamaBear (`d=3`), and PapaBear (`d=4`) digit-radix `2^{10}` and byte-size invariants | `threebears_ring_element_bytes`, `ring_element_bytes_eq`, `ring_element_bits_divisible_by_eight`, `threebears_pk_sizes`, `pk_bytes_concrete`, `pk_bytes_step`, `threebears_solinas_split_limb`, `solinas_limbs_cover_element`, `threebears_security_rank_monotone`, `lwe_subdimension_concrete` | [`ThreeBearsSuite.lean`](VerifiedThreeBears/ThreeBearsSuite.lean) |

Total machine-checked declarations audited: **33** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Inter-Limb Carry Contamination Between AdjacentPlaintext Slots in `ℤ / Nℤ` ([`IntegerLWECarry.lean`](VerifiedThreeBears/IntegerLWECarry.lean))**:
   - **Open Problem During Verification**: Unlike polynomial Ring-LWE where coefficients mod `q` never carry into neighbors, ThreeBears works modulo the *huge integer* `N = 2^{3120} - 2^{1560} - 1`. Naive polynomial formulas omitting inter-limb carries miscompute limb `i + 1` by `+1` whenever limb `i` wraps below `0` or above `2^{10} - 1`!
   - **Our Solution**: We construct an explicit carry-contamination witness comparing polynomial vs. integer evaluation at `x = 1024`, and prove exact boundedness of the propagated carry (`carry ∈ {-1, 0, 1}` / bounded inner-product carry) inside the `2^{10}` limb window.
2. **Middle-Limb Sign Asymmetry in `x^{2m} ≡ x^m + 1` ([`GoldenSolinasRing.lean`](VerifiedThreeBears/GoldenSolinasRing.lean))**:
   - **Open Problem During Verification**: Confusing `x^{2m} - x^m - 1` (golden Solinas, positive `+x^m + 1` wrap) with cyclotomic `x^{2m} - x^m + 1` flips the sign of `A_1 B_1` in the upper half!
   - **Our Solution**: We prove exact modular Karatsuba reduction directly modulo `x^{2m} - x^m - 1`.

## Scope

This repository mechanizes golden-ratio Solinas modular reduction, inter-limb integer carry bounds, quarter-limb reconciliation + 2-error FEC combinatorics, and BabyBear/MamaBear/PapaBear parameters of ThreeBears.

## Axiom Audit

[`VerifiedThreeBears/Audit/Axioms.lean`](VerifiedThreeBears/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedThreeBears/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_threebears,
  author       = {Xu, Hao},
  title        = {{Verified ThreeBears}: A {Lean~4} Formalization of Golden-Ratio Solinas Prime `p^{312}-p^{156}-1` Reduction, Clarified Carry Propagation, and {I-MLWE} Key Agreement},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-threebears}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *ThreeBears: A Post-Quantum Public-Key Cryptosystem* by Mike Hamburg ([IACR ePrint 2017/602](https://eprint.iacr.org/2017/602)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
