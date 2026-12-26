# Parity and variation on actual subgroup pairs

Jin Xu · [Subgroup Permutability in Generalized Dicyclic Groups and Parity Limits](https://doi.org/10.5281/zenodo.25646228) · [ORCID](https://orcid.org/0009-0006-3097-0405)

Additional proof snapshot for preprint v1. These files extend the Lean proofs available in the original archive.

Uniform variation, convergence of all moments and equality of the two limit distributions for odd multiplicities, for actual pairs of external subgroups.

Lean 4.37.1 with Std. Run `lake build Solution` and `lake comparator --json`.
Solution contains complete proofs for the statements listed below.
Challenge contains only statements with placeholders and their underlying definitions.
The comparator checks the named types and the actual proofs. A preflight is separate from registration.
Jin Xu planned the research, participated in formalization and checked the results. OpenAI Codex assisted in mathematical reasoning, writing, Lean proofs, testing and statement preparation.

## Targets for comparison

### Groups

[Dicyclic.Inversion.Base.minus](Foundations.lean#L637), [Dicyclic.Inversion.Projection.label_eq_iff](Foundations.lean#L1016), [Dicyclic.Inversion.Base.int_mem](Foundations.lean#L1097), [Dicyclic.Inversion.Base.join](Foundations.lean#L1186), [Dicyclic.Inversion.Base.join_le_iff](Foundations.lean#L1201)

### GroupTypes

[Dicyclic.Types.prune](Foundations.lean#L2148), [Dicyclic.Types.masks_cover](Foundations.lean#L2182), [Dicyclic.Types.positive](Foundations.lean#L2208), [Dicyclic.Types.Iso.order_eq](Foundations.lean#L2315), [Dicyclic.Types.order_strict](Foundations.lean#L2354), [Dicyclic.Types.rep_tag](Foundations.lean#L2391), [Dicyclic.Types.order_tag](Foundations.lean#L2397), [Dicyclic.Types.index_tag](Foundations.lean#L2402), [Dicyclic.Types.below_iff](Foundations.lean#L2408), [Dicyclic.Types.index_divides](Foundations.lean#L2411), [Dicyclic.Types.homogeneous](Foundations.lean#L2421)

### CyclicLimits

[Dicyclic.CyclicLimits.cons_surj](FoundationsB.lean#L4770)

### Cover

[Dicyclic.Cover.reduce_onto](FoundationsB.lean#L5686), [Dicyclic.Cover.reduce_add](FoundationsB.lean#L5695), [Dicyclic.Cover.Onto.zero](FoundationsB.lean#L5709), [Dicyclic.Cover.Onto.neg](FoundationsB.lean#L5714)

### ActualLaw

[Dicyclic.ActualLaw.ambient](Solution.lean#L1318), [Dicyclic.ActualLaw.normalized](Solution.lean#L1323), [Dicyclic.ActualLaw.sample_eq](Solution.lean#L1326), [Dicyclic.ActualLaw.weighted_eq](Solution.lean#L1335), [Dicyclic.ActualLaw.normalizer_eq](Solution.lean#L1346), [Dicyclic.ActualLaw.expect](Solution.lean#L1354), [Dicyclic.ActualLaw.external_test](Solution.lean#L1371), [Dicyclic.ActualLaw.quotient_test](Solution.lean#L1379), [Dicyclic.ActualLaw.external_q](Solution.lean#L1387)

### TestLimit

[Dicyclic.TestLimit.first_ge](Solution.lean#L3791), [Dicyclic.TestLimit.large](Solution.lean#L3799), [Dicyclic.TestLimit.part_eq](Solution.lean#L3811), [Dicyclic.TestLimit.tail](Solution.lean#L3828), [Dicyclic.TestLimit.truncate](Solution.lean#L3851), [Dicyclic.TestLimit.uniform_part](Solution.lean#L3865), [Dicyclic.TestLimit.uniform](Solution.lean#L3892), [Dicyclic.TestLimit.regular](Solution.lean#L3907), [Dicyclic.TestLimit.odd_uniform](Solution.lean#L3923), [Dicyclic.TestLimit.odd_test](Solution.lean#L3931), [Dicyclic.TestLimit.odd_cut](Solution.lean#L3938)

### ParitySamples

[Dicyclic.FlagPairs.samples_free](Solution.lean#L5589), [Dicyclic.FlagPairs.gaussian_limit](Solution.lean#L5594), [Dicyclic.FlagPairs.parity_moments](Solution.lean#L5599), [Dicyclic.FlagPairs.parity_laws](Solution.lean#L5607), [Dicyclic.FlagPairs.exterior_point](Solution.lean#L5623), [Dicyclic.FlagPairs.opposite](Solution.lean#L5635), [Dicyclic.FlagPairs.all_ranks](Solution.lean#L5663), [Dicyclic.FlagPairs.event_unit](Solution.lean#L5686), [Dicyclic.FlagPairs.event_eq](Solution.lean#L5691), [Dicyclic.FlagPairs.exterior_uniform](Solution.lean#L5702), [Dicyclic.FlagPairs.exterior_success](Solution.lean#L5714), [Dicyclic.FlagPairs.exterior_moment_eq](Solution.lean#L5734), [Dicyclic.FlagPairs.exterior_limit](Solution.lean#L5739), [Dicyclic.FlagPairs.exterior_bound](Solution.lean#L5748)

### ActualTests

[Dicyclic.ActualTests.rat_clear](Solution.lean#L5771), [Dicyclic.ActualTests.clear](Solution.lean#L5780), [Dicyclic.ActualTests.expectation](Solution.lean#L5800), [Dicyclic.ActualTests.mult](Solution.lean#L5825), [Dicyclic.ActualTests.sign](Solution.lean#L5827), [Dicyclic.ActualTests.parity](Solution.lean#L5830), [Dicyclic.ActualTests.tv](Solution.lean#L5839), [Dicyclic.ActualTests.decay](Solution.lean#L5846), [Dicyclic.ActualTests.error_decay](Solution.lean#L5856), [Dicyclic.ActualTests.same_cut](Solution.lean#L5859), [Dicyclic.ActualTests.open_limit](Solution.lean#L5885), [Dicyclic.ActualTests.wider](Solution.lean#L5893), [Dicyclic.ActualTests.distribution](Solution.lean#L5897), [Dicyclic.ActualTests.ranks_parity](Solution.lean#L5913), [Dicyclic.ActualTests.ranks_diverge](Solution.lean#L5916), [Dicyclic.ActualTests.odd_laws](Solution.lean#L5919), [Dicyclic.ActualTests.is_test](Solution.lean#L5938), [Dicyclic.ActualTests.external_tv](Solution.lean#L5941), [Dicyclic.ActualTests.quotient_tv](Solution.lean#L5950), [Dicyclic.ActualTests.full_probability](Solution.lean#L5961), [Dicyclic.ActualTests.probability_sum](Solution.lean#L5982)
