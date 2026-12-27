# The evolution of endogenous correlation in symmetric games

Paul G. Harrald · Research materials for manuscript v9.3

[Lean proofs](DevicesV6.lean) · [Result-by-result guide](V6_Lean_Report.md) · [Verification log](verification.log)

The original [v8 formalisation](https://doi.org/10.5281/zenodo.25633147) covers four main theorems, Theorem A, three propositions and two corollaries. The proofs retain the v6 identifiers because the formal statements were unchanged through v9. The later illustrative eye-colour calculation is outside the formalisation.

The original project title was *Devices of Difference*. The Lean source and log retain that title to preserve the verified checksum. Version 9 adds [Comparison.lean](Comparison.lean) for Corollary 3 and its [verification log](comparison.log).

### Check the proofs

With elan and Git installed, run the following from the repository root. The initial download requires internet access.

```sh
lake update
lake exe cache get
lake env lean -j 3 DevicesV6.lean
```

Lean and mathlib are pinned to v4.24.0. The final commands in the source print the axiom dependencies of 21 results. Compare with verification.log.

### Reproduce the examples and figures

From the repository root, run `python3 verify_v7.py` with standard Python 3. To regenerate the PDFs for Figures 1–3 and 5 run `python3 figures.py` with NumPy, Matplotlib and a working pdfLaTeX installation including PGF. This overwrites the four PDFs in the current directory.

| Figure | File |
|---|---|
| 1. Joint choices | [pairs.pdf](pairs.pdf) |
| 2. Role assignments | [roles.pdf](roles.pdf) |
| 3. Stability boundary | [boundary.pdf](boundary.pdf) |
| 4. Signals and rounds | [comparison.pdf](comparison.pdf) |
| 5. Repertoire size | [invasion.pdf](invasion.pdf) |

ChatGPT assisted with the Lean formalisation, numerical checks and figure code. The figures illustrate mathematical models. No empirical data were used.

### Version 9 supplement

Run `python3 comparison_figure.py` to regenerate Figure 4 (comparison.pdf). Run `python3 check_entry.py` for exact checks of the entry example.

Run `lake env lean Comparison.lean` after the dependency setup above. Comparison.lean is independent of the v8 proof file. See comparison.log for the axiom reports and source hash. The namespace Comparison defines w by the announcement recursion and W by the cycle payoff. odds proves the power identity. finiteTest proves the finite comparison with positive denominators cleared. limit proves convergence. strictTest compares W to L. everyFinite proves the weak threshold for strict dominance at all finite horizons. threeRatio proves the square-root cutoff. The input payoff formulae and the interpretation as strategic behaviour are outside this supplementary Lean proof.

### Version 9.3 maintenance release

See the [change log](CHANGELOG.md). To reproduce the [independent numerical audit](audit.py), install SymPy in your Python environment and run the following from the repository root with assertions enabled.

```sh
python3 audit.py > reproduced.txt
diff -u results.txt reproduced.txt
```

The [reference output](results.txt) records the numerical checks. The audit uses exact arithmetic before formatting the printed decimal values. A displayed value rounded to 1 may be strictly below 1. The audit is separate from the Lean proofs.
