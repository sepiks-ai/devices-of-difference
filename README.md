# The evolution of endogenous correlation in symmetric games

Paul G. Harrald · Research materials for manuscript v8

[Lean proofs](DevicesV6.lean) · [Result-by-result guide](V6_Lean_Report.md) · [Verification log](verification.log)

The formalisation covers four main theorems, Theorem A, three propositions and two corollaries. The proofs retain the v6 identifiers because the formal statements were unchanged through v8. The later illustrative eye-colour calculation is outside the formalisation.

The original project title was *Devices of Difference*. The Lean source and log retain that title to preserve the verified checksum. The numerical examples are unchanged from v7.

### Check the proofs

With elan and Git installed, run the following from the repository root. The initial download requires internet access.

```sh
lake update
lake exe cache get
lake env lean -j 3 DevicesV6.lean
```

Lean and mathlib are pinned to v4.24.0. The final commands in the source print the axiom dependencies of 21 results. Compare with verification.log.

### Reproduce the examples and figures

From the repository root, run `python3 verify_v7.py` with standard Python 3. To regenerate the four vector PDFs run `python3 figures.py` with NumPy, Matplotlib and a working pdfLaTeX installation including PGF. This overwrites the four PDFs in the current directory.

| Figure | File |
|---|---|
| 1. Joint choices | [pairs.pdf](pairs.pdf) |
| 2. Role assignments | [roles.pdf](roles.pdf) |
| 3. Stability boundary | [boundary.pdf](boundary.pdf) |
| 4. Repertoire size | [invasion.pdf](invasion.pdf) |

ChatGPT assisted with the Lean formalisation, numerical checks and figure code. The figures illustrate mathematical models. No empirical data were used.
