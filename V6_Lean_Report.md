# The evolution of endogenous correlation in symmetric games · v8
## Lean verification register

The ten labelled results in Paul G. Harrald’s manuscript are formalised in DevicesV6.lean. Search for each declaration below within the Devices namespace. The final commands report the axioms used by 21 declarations, including the main results and supporting constructions.

| Manuscript | Lean declarations | What to check against the text |
|---|---|---|
| Proposition 1 | proposition1 | The four encounter payoffs give the decomposition for separate resident and mutant signal laws. The resident retains its own weights in a mixed encounter. |
| Theorem 1 | theorem1, pairDelta, criticalShare | With two circulating labels and a resident best replying to itself, a positive gap between two best replies is necessary and sufficient for invasion at fixed signal frequencies. |
| Proposition 2 | payoff, proposition2 | Symmetric joint law with fixed marginals. The second proof counts each unordered pair once using a strict order. |
| Theorem 2 | theorem2, smallInvader | Preserving both marginals, either sign of a nonzero supported coefficient suffices. The construction permits arbitrarily small changes. The equivalence requires no Nash hypothesis. |
| Corollary 1 | supported, corollary1, allSignals | Mixed ESS implies the strict sign on distinct supported actions. The extension allows a previously unused signal. |
| Corollary 2 | corollary2 | Probability laws on a measurable space, closure under mixtures and conditioning, integrable product payoffs and two disjoint events of positive mass. |
| Proposition 3 | proposition3, thresholdShare | A twice continuously differentiable payoff and local optimality yield the second-order expansion. The signal probability product stays on the right to avoid division by zero. The sign test concerns the quadratic term. At equality higher orders may matter. |
| Theorem 3 | existence, two, fullIff | Under quasi-strictness at every symmetric equilibrium, the criterion is equivalent to existence over finite alphabets. The proof constructs a three-label convention. The two-label construction has additional payoff conditions. |
| Theorem 4 | fullTheorem4, attained, equation2 | For the specified full-support equilibrium with a common ESS on ties, strict responses off ties and constant mean pair payoff, both extrema are attained. The inequality is multiplied by the positive repertoire size. |
| Theorem A | theoremA | With at least two available signals, the unrestricted test includes the pure-action reduction and sufficiency of at most two mutant labels. |

## Interpretation

Invades means a strict fitness advantage at every sufficiently small positive mutant share. The ESS comparison identifies behaviour after own signals emitted with probability zero. For the stability results, nashIff connects conditional optimality and equal label returns to the expected-payoff definition of Nash equilibrium. The existence result and the test of a specified convention have different hypotheses. Neither implies convergence of an evolutionary process.

Lean checks the formal statements and their proofs. Matching those statements to the intended model remains a human judgement. Examples, historical priority and biological interpretations fall outside this audit.

## Reproduction

The accompanying archive pins Lean and mathlib to v4.24.0. With elan and Git installed, unpack the archive and run these commands from the directory containing lakefile.toml. Initial dependency retrieval requires network access.

```sh
lake update
lake exe cache get
lake env lean -j 3 DevicesV6.lean
```

The recorded run used the Lean compiler directly with mathlib on LEAN_PATH. The log includes the compiler version and SHA-256 of the checked source. All 21 reports list only propext, Classical.choice and Quot.sound. There are no admitted proofs or project-specific axioms.
