> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# f-conj-center-test-lean

Standalone, zero-import Lean `4.37.1` formalization of the general distance-to-centers submodularity and F-curve defect framework from **arXiv:2612.44928v1** (Valery Alexeev, *"Counterexamples to the F-conjecture in positive characteristic"*, December 28, 2026).

- **Author / Maintainer:** Jarett Dunn (`@staccoverflow`)
- **License:** MIT
- **Dependencies:** None (zero Mathlib, zero `Std`, zero `import` statements, zero `set_option`)
- **Lean Version:** `leanprover/lean4:v4.37.1` (`-DautoImplicit=false`)
- **Hygiene:** zero `sorry`, zero `native_decide`, zero custom axioms; `5/17` public theorems (`5/22` total incl. private helpers) use **zero axioms** and remaining theorems use only `[propext, Classical.choice, Quot.sound]`.

## Honest Scope

This file formalizes unconditionally for **all `n`, all weights `w : Fin n -> Nat`, and all finite nonempty lists of centers** the discrete submodularity and distance framework from Section 2 of arXiv:2612.44928v1:

- `sorting_bits_no_more_mismatches`, `bdiff_triangle`, `bdiff_symm`, `bdiff_self`, `bdiff_not`: zero-axiom Boolean primitives.
- `wdist_symm`, `wdist_self`, `wdist_compl`, `wdist_triangle`, `wdist_submod_step`: weighted Hamming distance properties.
- `minDist_exists_minimizer`, `minDist_le_mem`: existence of a minimizing center for every subset.
- `distbasic_empty_and_le_wsize`, `distbasic_lipschitz`: Lemma `lem:distbasic` (1) and (2).
- `submod_of_centers` (**Lemma `lem:submod`**): pairwise center submodularity implies global submodularity for all subsets `I, J`.
- `centertest_defect_nonpos`: Proposition `prop:centertest` defect nonpositivity inequality.
- `odd_prime_power_marked_points`: exact marked-point counts (`p = 2, 3, 5, 7 -> n = 33, 28, 40, 17`; `q >= 11 -> n = 2(q+1) >= 24`).

*(Note: header docstring lines 10-11 refer to `centertest_defect_identity` and `counterexample_small_params`; the actual exported theorem names are `centertest_defect_nonpos` and `odd_prime_power_marked_points`.)*

It does **not** formalize the algebraic geometry of `M_bar_{0,n}` curves in characteristic `p` or the descent lemma over rational curves.

## Public Theorems & Axiom Footprints

| Theorem | Axioms |
| --- | --- |
| `FConjCenterTest.sorting_bits_no_more_mismatches` | none (`0` axioms) |
| `FConjCenterTest.bdiff_triangle` | none (`0` axioms) |
| `FConjCenterTest.bdiff_symm` | none (`0` axioms) |
| `FConjCenterTest.bdiff_self` | none (`0` axioms) |
| `FConjCenterTest.bdiff_not` | none (`0` axioms) |
| `FConjCenterTest.wdist_symm` | `[propext, Classical.choice, Quot.sound]` |
| `FConjCenterTest.wdist_self` | `[propext, Classical.choice, Quot.sound]` |
| `FConjCenterTest.wdist_compl` | `[propext, Classical.choice, Quot.sound]` |
| `FConjCenterTest.wdist_triangle` | `[propext, Classical.choice, Quot.sound]` |
| `FConjCenterTest.wdist_submod_step` | `[propext, Classical.choice, Quot.sound]` |
| `FConjCenterTest.minDist_exists_minimizer` | `[propext, Classical.choice, Quot.sound]` |
| `FConjCenterTest.minDist_le_mem` | `[propext, Classical.choice, Quot.sound]` |
| `FConjCenterTest.distbasic_empty_and_le_wsize` | `[propext, Classical.choice, Quot.sound]` |
| `FConjCenterTest.distbasic_lipschitz` | `[propext, Classical.choice, Quot.sound]` |
| `FConjCenterTest.submod_of_centers` | `[propext, Classical.choice, Quot.sound]` |
| `FConjCenterTest.centertest_defect_nonpos` | `[propext, Classical.choice, Quot.sound]` |
| `FConjCenterTest.odd_prime_power_marked_points` | `[propext, Classical.choice, Quot.sound]` |

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false FConjCenterTest.lean
shasum -a 256 -c SHA256SUMS.txt
```
