# MasseyProductsLean

Lean proofs accompanying [Peikai Qi, *Massey products with restricted ramification over number fields*, arXiv:2612.24443v1](https://arxiv.org/abs/2612.24443v1) · [Author's academic homepage](https://peikaiqi.github.io/)

This project checks the principal vanishing and ramification results in **Lean 4.33.1**. It includes an alternative proof of the absolute vanishing theorem due to Harpaz and Wittenberg. Some intermediate passages remain partial or outside this project. Start with the [version map](VERSIONS.md), [theorem index](THEOREM_INDEX.md) and [mathematical audit](MATH_AUDIT.md).

| Result | Lean entry |
|---|---|
| Theorem 1.1 for every number field, prime and length at least three | [Challenge](Challenge.lean), [Final20](Final20.lean), [Solution](Solution.lean) |
| Property 1.3 and D1/D2, including rank one, rank two and p = 2 | [Property21](Property21.lean), [Rank21](Rank21.lean), [Canonical21](Canonical21.lean) |
| 1.4, 1.5 and 9.3, including the strict density criterion | [Main18](Main18.lean), [Results21](Results21.lean), [Consequences21](Consequences21.lean) |
| 9.4 and the simultaneous projective bound | [Main18](Main18.lean), [Solution](Solution.lean) |
| Splitting and sparse sets, 1.6 and 10.1–10.3 | [Splitting21](Splitting21.lean), [Sparse21](Sparse21.lean), [Consequences21](Consequences21.lean) |

For the restricted results, the field contains the p-th roots of unity and the set of places contains the primes above p. Under the hypotheses of [Theorem 9.4](Main18.lean#L55), fixing the first character allows at most **3d** additional primes, where d is the dimension of the original mod-p character space. A single enlargement for all tuples and lengths needs at most **3d(pᵈ − 1)/(p − 1)** additional primes. This quantitative strengthening goes beyond v1. A, B and Remark 9.5 are labels from a separate author draft.

[Theorem 1.5](Consequences21.lean#L19) gives a sufficient condition when the Dirichlet density is **strictly greater than 1 − (p − 1)/p²**. The project makes no sharpness claim at equality.

## Review or reproduce

Run `python3 scripts/check_release.py` for an offline integrity check. Read the [reproduction guide](REPRODUCTION.md) and [upstream terms](INTERFACES.md) before building. The historical arithmetic dependency is acquired separately. The verification uses no manuscript, API service or private project directory.

The [verification configuration](verification.json) covers 69 declarations. The [results](audit/results.json) record their axiom dependencies. See [readable types](audit/statements.txt), [definitions](audit/definitions.txt), [build evidence](audit/build-report.md) and [release notes](RELEASE_NOTES.md). The recorded local verification replayed all 134 modules and separately replayed 21 principal modules. The only axioms used across the 69 targets were `propext`, `Classical.choice` and `Quot.sound`. The [workflow](.github/workflows/verify.yml) checks the inventory only. Hosted arithmetic compilation is disabled.

## Attribution and terms

See [CITATION.cff](CITATION.cff), [NOTICE](NOTICE) and [the dependency inventory](DEPENDENCIES.md). Original project contributions are licensed under the [Apache License 2.0](LICENSE). Tau Ceti adaptations retain their [upstream license](LICENSES/TauCeti-Apache-2.0.txt) and notices. No historical GroundTheory or Development source or compiled objects are distributed. Confirm permission for your intended use before obtaining or building those dependencies.
