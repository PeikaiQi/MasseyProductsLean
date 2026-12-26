# MasseyProductsLean v1.0.0

Lean 4.33.1 formalization accompanying Peikai Qi, [*Massey products with restricted ramification over number fields*, arXiv:2612.24443v1](https://arxiv.org/abs/2612.24443v1).

## Mathematical scope

* Theorem 1.1 gives an alternative proof of the Harpaz–Wittenberg vanishing theorem over all number fields, for every prime and length at least three.
* Property 1.3, the restricted criteria in 1.4, 1.5 and 9.3, and the splitting and sparse-set results in 1.6 and 10.1–10.3 are covered under their stated hypotheses. The density criterion is strictly greater than 1 − (p − 1)/p². Sharpness at equality is outside this release.
* Under 9.4, at most 3d additional primes suffice with the first character fixed. The simultaneous estimate 3d(pᵈ − 1)/(p − 1) strengthens v1. The [version map](VERSIONS.md) distinguishes draft labels from the published numbering. The [index](THEOREM_INDEX.md) identifies partial and open intermediate claims.

## Evidence and reproduction

The [local verification report](audit/build-report.md) records replay of 134 project modules, separate replay of 21 principal modules and two axiom checks on 69 declarations. The only axioms across the targets are `propext`, `Classical.choice` and `Quot.sound`. The expanded signature SHA-256 is `a038c5ac2439fc80c989e5b2e257399152b6cdb15a05b361e6ebb8f7f64f70af`.

Run `python3 scripts/check_release.py` from the extracted source directory. GitHub Actions checks inventory only. For kernel verification, follow the [Linux instructions](REPRODUCTION.md) with the pinned Mathlib and authorized access to the 822 historical arithmetic modules. The recorded builds used warm package caches.

## Distribution

Original contributions are [Apache-2.0](LICENSE). Keep [Tau Ceti attribution and notices](NOTICE). The [historical arithmetic dependency](DEPENDENCIES.md) is separate. No GroundTheory or Development source or binaries are included. The [interface review](INTERFACES.md) explains the unresolved historical terms. Confirm permission before retrieval and compilation. Hosted arithmetic builds are disabled.
