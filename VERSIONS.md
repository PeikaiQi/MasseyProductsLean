# Manuscript versions and principal results

The public reference is [Peikai Qi, arXiv:2612.24443v1](https://arxiv.org/abs/2612.24443v1), submitted 15 December 2026. The [published TeX source](https://arxiv.org/src/2612.24443v1) and the separately checked author draft have distinct fingerprints. The [full index](THEOREM_INDEX.md) uses **draft** line numbers. This table supplies the public cross-reference for every principal claim. The symbols A, B and 9.5 are local editorial labels.

| Public v1 reference and TeX lines | Author draft | Checked result and scope |
|---|---|---|
| 1.1 · 87–95 | 1.1 · 198–206 | [PhaseTwenty.theorem_1_1](Final20.lean) for every number field and prime, all lengths at least three |
| Property 1.3 · 601–607 and Definition 7.2 · 3314–3334 | 1.3 · 717–723 and 7.2 · 3431–3451 | [property13_iff](Property21.lean), with coverage of primes above p. [ranks and binary](Rank21.lean) and [canonicalClass and canonicalValue](Canonical21.lean) support the interpretation |
| 1.4 · 611–616 | 1.4 · 727–732 | [theorem14](Main18.lean) with D1 and D2. [propertyVanishing](Results21.lean) for the equivalent field condition |
| 1.5 · 628–635 | 1.5 · 745–752 | [theorem1_5](Consequences21.lean) with **strict** density greater than 1 − (p − 1)/p² |
| 1.6 · 643–645 | 1.6 · 760–762 | [corollary10_3](Consequences21.lean), allowing a prescribed finite set |
| Lemma 7.3 · 3340–3343 | 7.3 · 3457–3460 | [fullProperty](Results21.lean) followed by [tests](Property21.lean) |
| 9.3 · 4114–4118 | 9.3 · 4231–4235 | [corollary9_3](Results21.lean) from the full Frobenius hypothesis |
| 9.4 · 4136–4156 | 9.4 · 4249–4254 | [theorem94](Main18.lean) provides a common finite enlargement and, for each fixed first entry, one adding at most **3d** primes, inside S |
| 9.4 specialized to all places | Theorem A · 122–150 | [theoremA](Main18.lean) also gives the stronger projective bound. The designation A is absent from v1 |
| 1.5 together with 10.3 | Theorem B · 166–181 | [theoremB](Interface18.lean) checks the conjunction under the roots hypothesis. The designation B is absent from v1 |
| Additional quantitative conclusion beyond v1 9.4 | Introductory remark · 151–162 and Remark 9.5 · 4283–4306 | [theorem9_4_and_remark9_5](Solution.lean) gives **3d(pᵈ − 1)/(p − 1)** for a common enlargement. v1 has no Remark 9.5 |
| 10.1 · 4200–4213 | 10.1 · 4319–4332 | [proposition10_1](Splitting21.lean) combines full Frobenius, reciprocal-degree density and the implication for supersets. [primeToP](Consequences21.lean) covers the special case |
| 10.2 · 4243–4248 | 10.2 · 4362–4367 | [sparseFull](Sparse21.lean) including arbitrary finite adjunction |
| 10.3 · 4290–4294 | 10.3 · 4409–4413 | [corollary10_3](Consequences21.lean) on a single set with all the claimed properties |

Here d is the dimension of the mod-p character space at the base. Fixing a first character before choosing primes differs from choosing one enlargement for all tuples. No other proposed simultaneous estimate or sharpness result at equality is claimed. The checks use the actual restriction maps. Detailed hypotheses appear in the [readable signatures](audit/statements.txt) and [definitions](audit/definitions.txt).

Eleven of twelve paired statement bodies match after removing labels and whitespace. In the twelfth, 9.4, v1 spells out the quantified statement. The draft instead refers to A for the enlargement properties. The comparison of A, B and the additional projective bound is mathematical, not a text match. See [version data](versions.json). Neither manuscript is distributed.
