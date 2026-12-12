# Asymptotic Foulkes' conjecture in every fixed dimension

[![Lean CI](https://github.com/Galuisss/foulkes-fixed-dimension-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Galuisss/foulkes-fixed-dimension-lean/actions/workflows/lean.yml)

Lean 4 formalization of Xuyang Peng's *Asymptotic Foulkes' conjecture in every fixed dimension*.

For each dimension $d$ there is a threshold $a_0(d)$ such that, for all $b\ge a\ge a_0(d)$, the Schur multiplicities of $\operatorname{Sym}^a(\operatorname{Sym}^b\mathbb C^d)$ are bounded by those of $\operatorname{Sym}^b(\operatorname{Sym}^a\mathbb C^d)$. Lean also proves the corresponding $\operatorname{GL}_d(\mathbb C)$-equivariant embedding, finiteness of the exceptional degree pairs, and the two quantitative gain bounds in the paper.

| Paper result | Declaration in [`Foulkes.FixedScale`](Foulkes/FixedTheorem.lean) |
| --- | --- |
| Theorem 1.1 | `fixed_dimension` |
| Finitely many exceptional pairs | `fixed_dimension_finite_exceptions` |
| Theorem 1.2 | `quantitative_gain` |

[FixedComparison](Foulkes/FixedComparison.lean) combines the sequential regions into a uniform threshold, and [FixedTheorem](Foulkes/FixedTheorem.lean) supplies the comparison in each region. [FixedComparison](Foulkes/FixedComparison.lean) also handles dimensions one and two by Hermite reciprocity. The large-degree comparison and the finite-exception argument use [Sra's square bound](Foulkes/DiagonalKernel.lean).

## Verification

With Elan installed, run from this directory.

```sh
lake exe cache get
./verify.sh
```

The project pins Lean 4.35.0 and Mathlib in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The script builds the proofs from source with warnings treated as errors and runs the theorem and axiom audit in [Audit.lean](Audit.lean). It exports the safe project declarations with their transitive dependencies, replays them in the Lean kernel, and checks the same export with Nanoda. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Upstream code

The project reuses the [OpenAI symmetric-power model and Foulkes–Howe map](Foulkes/Upstream/README.md), [Tau Ceti's tableau and analytic lemmas](Foulkes/TauCeti/UPSTREAM.md), and [a Taylor remainder estimate from Google DeepMind's PaperLib](Foulkes/PaperLib/UPSTREAM.md). Each directory includes its upstream license.
