# Invariant Gibbs measures for the one-dimensional quintic NLS in infinite volume: a Lean 4 formalization

[![Build and axiom audit](https://github.com/bbringmann/NLSInfiniteVolume/actions/workflows/build.yml/badge.svg)](https://github.com/bbringmann/NLSInfiniteVolume/actions/workflows/build.yml)
[![Comparator](https://github.com/bbringmann/NLSInfiniteVolume/actions/workflows/comparator.yml/badge.svg)](https://github.com/bbringmann/NLSInfiniteVolume/actions/workflows/comparator.yml)

A complete formalization, in [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4),
of the main results of

> Bjoern Bringmann and Gigliola Staffilani, *Invariant Gibbs measures for the one-dimensional quintic nonlinear
> Schrödinger equation in infinite volume*, [arXiv:2505.22478](https://arxiv.org/abs/2505.22478).

The formalization is by Bjoern Bringmann; the paper it formalizes is joint work of Bjoern Bringmann and
Gigliola Staffilani. The formalization follows the manuscript in [`sources/`](sources/) (PDF build of 2026-11-11), which differs slightly from the
arXiv version; all theorem, equation and line numbers below refer to it.

## Main results

For real $`3 \le p \le 5`$ and the nonlinear Schrödinger equation $`i \partial_t u + \partial_x^2 u = |u|^{p-1} u`$ on the
line, the paper constructs the infinite-volume Gibbs measure $`\mu`$ as the weak limit of the periodic Gibbs measures
$`\mu_{2^n}`$ and proves that it is invariant under a global dynamics obtained as the limit of the periodic flows
(Theorem 1.1). The key probabilistic input is a uniform tail estimate for $`\mu_L`$ (Theorem 1.3).

**Theorem 1.1 (Dynamics)**, [`InfiniteVolume/Frozen/Main/Dynamics.lean`](InfiniteVolume/Frozen/Main/Dynamics.lean):

```lean
theorem invariant_gibbs_dynamics (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (C η : ℝ) (hC : 1 ≤ C)
    (hη : 0 < η) :
    ∃ C' η' : ℝ → ℝ → ℝ,
      (∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T → 1 ≤ C' α T ∧ 0 < η' α T) ∧
    ∀ μ : ProbabilityMeasure C(ℝ, ℂ),
      Tendsto (fun n : ℕ ↦ gibbsPM p (2 ^ n) (by linarith) (by positivity)) atTop (𝓝 μ) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φL : ℕ → Ω → C(ℝ, ℂ)) (φ : Ω → C(ℝ, ℂ)) (uL : ℕ → Ω → C(ℝ × ℝ, ℂ)),
      (∀ n, Measurable (φL n)) → Measurable φ →
      (∀ n, P.map (φL n) = gibbs p (2 ^ n)) → P.map φ = (μ : Measure C(ℝ, ℂ)) →
      (∀ n : ℕ, P {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η)) <
          holderNorm 0 (Set.Icc (-((2 : ℝ) ^ n) ^ η) (((2 : ℝ) ^ n) ^ η))
            (fun x ↦ φ ω x - φL n ω x)} ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ (-η))) →
      (∀ n, ∀ᵐ ω ∂P, IsPeriodicNLSSolution p (2 ^ n) (φL n ω) (uL n ω)) →
      ∃ u : Ω → C(ℝ × ℝ, ℂ), Measurable u ∧
        (∀ᵐ ω ∂P, ∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T → ∀ a b : ℝ,
          Tendsto (fun n ↦ spaceTimeHolderNorm α T (Set.Icc a b)
            (fun z ↦ u ω z - uL n ω z)) atTop (𝓝 0)) ∧
        (∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T → ∀ n : ℕ,
          P {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η' α T)) <
              spaceTimeHolderNorm α T
                (Set.Icc (-((2 : ℝ) ^ n) ^ η' α T) (((2 : ℝ) ^ n) ^ η' α T))
                (fun z ↦ u ω z - uL n ω z)} ≤
            ENNReal.ofReal (C' α T * ((2 : ℝ) ^ n) ^ (-η' α T))) ∧
        (∀ᵐ ω ∂P, IsDistributionalNLSSolution p (u ω)) ∧
        (∀ᵐ ω ∂P, ∀ x, u ω (0, x) = φ ω x) ∧
        ∀ t : ℝ, P.map (fun ω ↦ (u ω).curry t) = (μ : Measure C(ℝ, ℂ))
```

**Theorem 1.3 (Measures)**, [`InfiniteVolume/Frozen/Main/Measures.lean`](InfiniteVolume/Frozen/Main/Measures.lean):

```lean
theorem gibbs_tail_estimate (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ R : ℝ, 10 ≤ R → ∀ t : ℝ, 1 ≤ t → ∀ L : ℝ, 10 ≤ L →
        gibbs p L {φ | ENNReal.ofReal (C * (Real.log R + t) ^ (2 / (p + 3))) ≤
            holderNorm 0 (Set.Icc (-R) R) φ} ≤
          ENNReal.ofReal (C * Real.exp (-c * t))
```

The objects in these statements are defined in [`InfiniteVolume/Frozen/Defs/`](InfiniteVolume/Frozen/Defs/), each next
to the formula it encodes:

| Manuscript | Lean |
|---|---|
| Theorem 1.1 (Dynamics) | `InfiniteVolume.invariant_gibbs_dynamics` |
| Theorem 1.3 (Measures) | `InfiniteVolume.gibbs_tail_estimate` |
| Proposition 3.11 (Coupling) | `InfiniteVolume.exists_gibbs_coupling` |
| the periodic flow used in Theorem 1.1 | `InfiniteVolume.periodic_flow` |
| (1.3), the Gaussian free field $`g_L`$ | `InfiniteVolume.gff`, `InfiniteVolume.gff_series_converges_ae`, `InfiniteVolume.gff_characterization` |
| (1.4), the Gibbs measure $`\mu_L`$ | `InfiniteVolume.gibbs`, `InfiniteVolume.gibbsPM`, `InfiniteVolume.gibbs_characterization` |
| Lemma 2.7 (Maximum tail estimate) | `InfiniteVolume.maximum_tail_estimate` |
| Lemma 2.8 (Kolmogorov's continuity theorem) | `InfiniteVolume.kolmogorov_continuity_estimate` |
| the norms $`C^\alpha(I)`$ and $`C^0_t C^\alpha_x`$ | `InfiniteVolume.holderNorm`, `InfiniteVolume.spaceTimeHolderNorm` |
| solutions of (1.1) on the line, and of the periodic problem (1.2) | `InfiniteVolume.IsDistributionalNLSSolution`, `InfiniteVolume.IsPeriodicNLSSolution` |

## Status

- Every result above is proved. The library contains no `sorry`, `admit`, `native_decide` or `axiom` declaration.
- Each theorem in the table depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`
  ([`scripts/axiom_audit.py`](scripts/axiom_audit.py)).
- `lake comparator` confirms that the proofs establish exactly the statements of a Challenge file that restates
  the ten definitions above and the five theorems `invariant_gibbs_dynamics`, `gibbs_tail_estimate`,
  `exists_gibbs_coupling`, `periodic_flow` and `gibbs_characterization`, importing only Mathlib (and, for a cache
  reset, the Lean core module `Lean.Meta.Tactic.AuxLemma`); the proofs are replayed by Lean's kernel and by the
  independent kernel nanoda (see [Checks](#checks)). The other theorems in the table are covered by the build and
  the axiom audit.

## Errata and deviations

Where a Lean statement or proof differs from the manuscript (conventions, the reading of an ambiguous phrase, a
specialized or strengthened statement, a different proof route), the difference is recorded in
[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md). It lists **0 errata and 25 deviations**; no
erratum affects the main results. The deviations a reader comparing the statements will meet first:

- $`\mu`$ has no standalone definition: Theorem 1.1 holds for every weak limit $`\mu`$ of $`\mu_{2^n}`$ in the space of
  probability measures on $`C(\mathbb R, \mathbb C)`$, and the Lean form of Proposition 3.11 also asserts that this limit exists (Deviation 3).
- "The unique global solution" of the periodic equation is a predicate (continuous, $`2\pi L`$-periodic, with the given
  datum, solving the equation in the sense of space-time distributions); existence, uniqueness and invariance of
  $`\mu_L`$ form the separate theorem `InfiniteVolume.periodic_flow` (Deviations 4 and 22).
- Theorem 1.1 adds two conclusions, measurability of $`u`$ and $`u(0) = \phi`$ (Deviation 5), and lets $`C'`$ and
  $`\eta'`$ also depend on $`p`$ (Deviation 6).
- Theorem 1.3 holds for every real $`L \ge 10`$, not only dyadic $`L`$ (Deviation 10).
- Several proofs follow routes other than the paper's (Deviations 14–25).

Where the manuscript relies on results from the literature that are not in Mathlib, the formalization proves them.
Two of these arguments are written out in [`docs/notes/`](docs/notes/): the periodic flow for real $`3 \le p \le 5`$
([`periodic-flow-strichartz.md`](docs/notes/periodic-flow-strichartz.md)) and the stochastic heat equation used for
the coupling ([`stochastic-heat-langevin.md`](docs/notes/stochastic-heat-langevin.md)).

## Building

The toolchain is pinned in [`lean-toolchain`](lean-toolchain) (Lean `v4.36.0-rc2`) and Mathlib in
[`lake-manifest.json`](lake-manifest.json) (tag `v4.36.0-rc2`). With [elan](https://github.com/leanprover/elan)
installed:

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
```

The library is about 90,000 lines in 149 files; a build without a project cache takes about 20 minutes on a GitHub
runner.

## Checks

```bash
python3 scripts/axiom_audit.py                  # axioms of the main results (after lake build)
python3 scripts/make_comparator_challenge.py --check
lake comparator                                 # needs bubblewrap (Linux)
```

`lake comparator` builds and exports [`Comparator/Challenge.lean`](Comparator/Challenge.lean) and
[`Comparator/Solution.lean`](Comparator/Solution.lean) inside a `bwrap` sandbox and judges them as configured in
[`comparator.json`](comparator.json). Add `--paranoid` to replay the proofs in every kernel bundled with Lean
(`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`). The Challenge is generated from the files in
[`InfiniteVolume/Frozen/`](InfiniteVolume/Frozen/) by [`scripts/make_comparator_challenge.py`](scripts/make_comparator_challenge.py);
its docstring explains the one kind of non-statement line it contains (a cache reset before each section). On macOS, where `bwrap` is not available,
`lake comparator --inadvisably-no-sandbox` runs the same check without the sandbox (put the toolchain's `bin`
directory on the `PATH` so that `nanoda_bin` is found).

Both workflows in [`.github/workflows/`](.github/workflows/) run these checks on pushes to `main` and on pull requests.

## Layout

| Path | Contents |
|---|---|
| [`InfiniteVolume/Frozen/`](InfiniteVolume/Frozen/) | the statements of the results and the definitions they use |
| [`InfiniteVolume/`](InfiniteVolume/) | the proofs, by topic (Gaussian free field, Gibbs measures, Littlewood–Paley theory, periodic and infinite-volume dynamics, couplings, stochastic heat equation, …) |
| [`Comparator/`](Comparator/), [`comparator.json`](comparator.json) | the `lake comparator` check |
| [`scripts/`](scripts/) | the axiom audit and the Challenge generator |
| [`sources/`](sources/) | the manuscript: LaTeX source, compiled PDF, bibliography and macro files, and its license |
| [`docs/`](docs/) | errata and deviations; supplementary notes |
| [`THIRD_PARTY/`](THIRD_PARTY/) | provenance and license of adapted third-party code |

## License

Everything outside [`sources/`](sources/) (the Lean code, scripts, documentation and workflows) is © 2026 Bjoern
Bringmann and licensed under the [Apache License 2.0](LICENSE). Some files adapt code from
[RegularityStructures](https://github.com/scottnarmstrong/RegularityStructures) by Scott Armstrong (Apache-2.0); they
carry its notice, and [`THIRD_PARTY/RegularityStructures/`](THIRD_PARTY/RegularityStructures/) records what was adapted.

The manuscript in [`sources/`](sources/) is not covered by the code license: it is © 2025–2026 Bjoern Bringmann
and Gigliola Staffilani and licensed under
[CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) ([`sources/LICENSE`](sources/LICENSE)). You
may share it unchanged and non-commercially, with attribution.

## Citation

If you use this formalization, please cite the paper (Bjoern Bringmann and Gigliola Staffilani,
[arXiv:2505.22478](https://arxiv.org/abs/2505.22478)) and this repository (by Bjoern Bringmann; see
[`CITATION.cff`](CITATION.cff)).
