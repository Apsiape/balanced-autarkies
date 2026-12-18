# Deterministic polynomial-time algorithms for balanced autarkies of bounded maximum deficiency

Nidhal Mghirbi and Seth Douglas

This package contains the [LaTeX manuscript](../main.tex), Lean proofs, verification records and separate finite checks. All commands below assume the directory containing the manuscript. Extract the archive before running them.

**Scope.** The general hitting bound in Theorem B is a hypothesis of the checked reduction to Theorem A. Proposition 6.1 is the last formalized step in the general hitting argument. Running times are analyzed on paper. Read the [proof guide and declaration index](lean/Guide.md) for the precise correspondence. The two proof libraries contain 62 and 69 audit targets. Two equivalence theorems and the maximum-support theorem complete the list.

## 1. Reproduce the machine checks

Use a Linux environment with Python 3.10 or newer, Git, curl, zstd and the official Lean 4.35.0 toolchain. With [elan](https://github.com/leanprover/elan) on the path, run

```sh
elan toolchain install leanprover/lean4:v4.35.0
python3 anc/lean/verify.py --cache
```

The first run needs network access for the pinned dependencies and Mathlib cache. The distribution contains source files only for the formalization. It omits toolchain binaries, downloaded dependencies, local build directories and compiled proofs. The Mathlib revision in each Lake manifest is `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep the manifests unchanged. When dependencies and their compiled files are already present, omit `--cache`. To reduce peak build memory, set `LEAN_NUM_THREADS=1` before the command. The default in the verifier is two threads.

A successful run ends with `Passed 134 audit targets.` The [recorded run](lean/verification.txt) is a comparison point. The script rebuilds the proofs and does not consume this record.

1. Lake compiles each project with the pinned toolchain. The verifier compares the names and axiom reports from Lean with [targets.txt](lean/targets.txt) and the extra declarations listed in [verify.py](lean/verify.py).
2. `leanchecker` replays the project modules. The verifier checks the set of replayed modules.
3. `leanexport` sends each group of named declarations with its dependencies to the independent Nanoda kernel checker. Both processes must succeed. The [policy](lean/nanoda.json) permits only `propext`, `Classical.choice` and `Quot.sound`. Overlapping dependencies are counted in each group.

This checks the stated Lean propositions. A hypothesis quantified in a theorem remains a hypothesis even when its axiom report passes.

## 2. Reproduce the finite computations

Use a POSIX shell, diff and Python 3.10 or newer. All Python files use the standard library.

```sh
sh anc/check.sh
```

The script runs seven programs. The checks for signed rows, the polynomial substitution and the four-label example are in `reductions.py`, `cube_lift.py` and `field_check.py`. The last of these tests a restricted family over GF(8). It makes no assertion about all possible realizations. The programs `order_one.py` and `depth8.py` concern Appendices A and B. The two further programs `matroid_section_check.py` and `pit_validate.py` test coefficient, minor and reciprocal identities.

Each run writes into `anc/replay/` and compares the output with the supplied text files. These finite checks are independent of the proof verifier.

## 3. Compile the paper

Use TeX Live 2025 with the packages listed in [main.tex](../main.tex). Keep the section files with the main file. Figures and references are part of the source. No external images, bibliography processor or shell escape are needed.

```sh
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
```

To check the distributed files on Linux, run `sha256sum -c anc/SHA256SUMS` from the same directory. The manifest covers the manuscript, source files, documentation and records in the source archive. It excludes its own checksum and all regenerated files.
