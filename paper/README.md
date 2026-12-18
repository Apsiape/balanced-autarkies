# Deterministic polynomial-time algorithms for balanced autarkies of bounded maximum deficiency

[Nidhal Mghirbi](https://orcid.org/0009-0005-6534-1118) and [Seth Douglas](https://orcid.org/0009-0007-4708-3252) · [finite.works](https://finite.works)

Version 1.0.0 · 13 December 2026 · [Paper, 38 pages](paper.pdf) · [Archive](https://doi.org/10.5281/zenodo.25136261) · [Citation](CITATION.cff)

## Abstract

How many variables can a partial assignment fix while giving every clause it touches both a true and a false literal? We find such a balanced autarky of maximum support in deterministic polynomial time whenever each subfamily has at most a fixed number of clauses more than variables. This resolves Conjecture 14.12.5 of Kleine Büning and Kullmann in the second edition of the Handbook of Satisfiability (2021), and establishes the polynomial-time recognition statements of Conjectures 14.12.1 and 14.12.2. The algorithm extends the known zero case to every fixed positive bound. It also decides whether a rectangular sign pattern with a fixed number of extra columns forces full row rank. For each solution, a tree isolates a term in a weighted polynomial so that it survives cancellation. Random evaluation gives a one-sided test for satisfiability. For a deterministic test we show that varying a bounded number of diagonal entries around a suitable point detects every nonzero linear combination of the relevant minors.

## Reading guide

[Theorems A and B](introduction.tex) appear on page 2. Sections 2–4 give the reduction, witness recovery and the sign-pattern application. The oracle reductions in Theorem 4.5 allow queries at lower parameter values. Sections 5–9 prove the uniform hitting bound. The exponent may depend on the bound. The fixed-parameter question in Conjecture 14.12.3 remains open.

Appendix A proves the sharp order-one bound and a general lower bound. Appendix B gives an eight-variable example. [Appendix C](checks.tex) lists the seven programs and their expected results. [Appendix D](formal.tex) describes the 134 audited Lean targets.

## Build the paper

Run these commands in this directory with TeX Live 2025. The last pass produces `main.pdf`. The distributed copy is named `paper.pdf`.

```sh
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
```

## Reproduce the checks

The [program guide](anc/README.md) gives prerequisites and commands. Run the seven finite computations with a POSIX shell, diff and Python 3.10 or newer. Each matching transcript produces a line ending in `passed`.

```sh
sh anc/check.sh
```

Use Linux with Lean 4.35.0 and the pinned Lake manifests. Install the toolchain with elan if needed. The cache option retrieves the compiled dependencies. Omit it if they are already present.

```sh
elan toolchain install leanprover/lean4:v4.35.0
LEAN_NUM_THREADS=1 python3 anc/lean/verify.py --cache
```

Expect `Passed 134 audit targets.` The [declaration index](anc/lean/Guide.md) links the exact statements. The formal argument for Theorem B reaches Proposition 6.1. The [maximum-support result](anc/lean/MaximumSupport.lean) assumes a computable uniform detection bound. The paper proves the remaining bound and analyzes running times.

Verify the snapshot from this directory with `sha256sum -c SHA256SUMS`. The [licensing notes](RIGHTS.md) describe the terms for the manuscript, programs and Lean sources.
