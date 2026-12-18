# Deterministic polynomial-time algorithms for balanced autarkies of bounded maximum deficiency

Nidhal Mghirbi and Seth Douglas. Version 1.0.0 (2026-12-13). [All versions on Zenodo (DOI 10.5281/zenodo.25136261)](https://doi.org/10.5281/zenodo.25136261).

**This is a preprint. It has not been peer reviewed.**

## Abstract

How many variables can a partial assignment fix while giving every clause it touches both a true and a false literal? We find such a balanced autarky of maximum support in deterministic polynomial time whenever each subfamily has at most a fixed number of clauses more than variables. This resolves Conjecture 14.12.5 of Kleine Büning and Kullmann in the second edition of the Handbook of Satisfiability (2021), and establishes the polynomial-time recognition statements of Conjectures 14.12.1 and 14.12.2. The algorithm extends the known zero case to every fixed positive bound. It also decides whether a rectangular sign pattern with a fixed number of extra columns forces full row rank. For each solution, a tree isolates a term in a weighted polynomial so that it survives cancellation. Random evaluation gives a one-sided test for satisfiability. For a deterministic test we show that varying a bounded number of diagonal entries around a suitable point detects every nonzero linear combination of the relevant minors.

## Contents

- `balanced-autarkies.pdf`: the paper.
- `paper/`: the LaTeX source and, in `paper/anc/`, the programs it describes.
- `paper/anc/lean/autarkies/` and `paper/anc/lean/hitting/`: the two Lean 4 projects. From each folder run `lake exe cache get` and then `lake build`. `paper/README.md` describes the full audit (`paper/anc/lean/verify.py`).
- `README.txt`: the archive's own description, with build and run instructions.

## Licensing

Text and figures: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). Programs in paper/anc/: MIT License, as follows. Licence texts: `LICENSE-CC-BY-4.0.txt`, `LICENSE-MIT.txt`.

## Citation

Please cite the paper through its Zenodo record, [doi:10.5281/zenodo.25136261](https://doi.org/10.5281/zenodo.25136261). `CITATION.cff` gives the same in machine-readable form.
