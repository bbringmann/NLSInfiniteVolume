# Errata and deviations

This record lists every place where the Lean statements and proofs of this repository differ
from the source they formalize, and why. There is one source: B. Bringmann and G. Staffilani,
*Invariant Gibbs measures for the one-dimensional quintic nonlinear Schrödinger equation in
infinite volume*, in the manuscript version dated 2026-11-11 that ships in
[`sources/`](../sources/) (LaTeX source
[`Bringmann_Staffilani_Infinite_Volume_NLS.tex`](../sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex)
and its compiled PDF). This version differs slightly from the arXiv version; all locations
below refer to the shipped version. A location gives the number printed in the compiled PDF
(Theorem 1.1, Lemma 3.14, equation (1.6), ...), the LaTeX label, and the line range in the
`.tex` file. Note that the measure estimate `intro:thm-measure` is printed as **Theorem 1.3**,
because Remark 1.2 shares the counter.

**Errata and deviations.** An *erratum* is a defect of the printed text itself. We call
something an erratum only if a printed assertion is false as printed. Where the printed
argument for a true step is incomplete, or where a step needs an argument the paper takes for
granted, the formalization supplies the argument, and we list this as a *deviation* (kind
"supplied argument"), not as an erratum. All other intentional differences are deviations as
well: conventions, readings of undefined notation, strengthened, specialized or reformulated
statements, and proofs that follow a route other than the paper's.

**Counting.** We count entries, not occurrences; one entry may group related occurrences.
Editorial misprints that affect no formal statement or proof (for example a dropped subscript
on an implicit constant inside a proof) are not listed.

**Main results.** No erratum was found. In particular no erratum affects the main results:
Theorem 1.1 (Dynamics), formalized as `InfiniteVolume.invariant_gibbs_dynamics`, and
Theorem 1.3 (Measures), formalized as `InfiniteVolume.gibbs_tail_estimate`. Both depend only on
the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations |
|---|---|---|
| Bringmann–Staffilani, manuscript dated 2026-11-11 | 0 | 25 |

## Bringmann–Staffilani, *Invariant Gibbs measures ... in infinite volume*

### Errata

None.

### Deviations

| # | Location | Kind | Lean statement |
|---|---|---|---|
| 1 | (1.3), lines 72–76 | convention; supplied argument | `InfiniteVolume.gff`, `InfiniteVolume.gff_series_converges_ae` |
| 2 | (1.4), lines 77–80 | convention | `InfiniteVolume.gibbs`, `InfiniteVolume.gibbs_characterization` |
| 3 | line 81; Lemma 3.14, line 1047 | reformulated | `InfiniteVolume.invariant_gibbs_dynamics`, `InfiniteVolume.exists_gibbs_coupling` |
| 4 | Theorem 1.1, line 92 | interpretation | `InfiniteVolume.IsPeriodicNLSSolution`, `InfiniteVolume.periodic_flow` |
| 5 | Theorem 1.1, lines 92–98 | strengthened | `InfiniteVolume.invariant_gibbs_dynamics` |
| 6 | Theorem 1.1, line 92 | interpretation | `InfiniteVolume.invariant_gibbs_dynamics` |
| 7 | Theorem 1.1, Proposition 3.11 | reformulated | `InfiniteVolume.invariant_gibbs_dynamics`, `InfiniteVolume.exists_gibbs_coupling` |
| 8 | (1.6); Proposition 4.2 | interpretation | `InfiniteVolume.spaceTimeHolderNorm`, `InfiniteVolume.mixedHolderNorm` |
| 9 | lines 180–191 | convention | `InfiniteVolume.holderNorm` |
| 10 | Theorem 1.3 | strengthened | `InfiniteVolume.gibbs_tail_estimate` |
| 11 | Lemmas 2.7 and 2.8 | strengthened; interpretation | `InfiniteVolume.maximum_tail_estimate`, `InfiniteVolume.kolmogorov_continuity_estimate` |
| 12 | range of `L` in Sections 3–5 | strengthened | intermediate results |
| 13 | Lemma 2.6, Corollary 3.10, Proposition 4.2, Sections 4–5 | specialized | intermediate results |
| 14 | Proposition 3.1 | different route | `InfiniteVolume.lintegral_exp_window_gibbs_le` |
| 15 | Lemma 3.9 | supplied argument; different route | `InfiniteVolume.lintegral_comparison_even_convex`, `InfiniteVolume.lintegral_gff_comparison` |
| 16 | Lemmas 2.1, 2.4, Corollary 2.3 and their uses | supplied argument; different route | `InfiniteVolume.norm_lowPass_le_local` |
| 17 | Corollaries 3.4, 3.10, Lemma 3.8 | different route; supplied argument | `InfiniteVolume.map_translate_gibbs` |
| 18 | Proposition 3.11 | different route | `InfiniteVolume.Coupling.exists_dyadic_coupling_chain` |
| 19 | Lemma 3.14, Corollary 3.6 | supplied argument | `InfiniteVolume.Stochastic.gibbs_invariant_she` |
| 20 | Lemma 3.2 (at β = 0), (3.45)–(3.47) | different route | `InfiniteVolume.Stochastic.shePsi_interior_bound`, `InfiniteVolume.Stochastic.sync_duhamel_ineq` |
| 21 | proof of Lemma 3.14, line 1060 | different route | `InfiniteVolume.Coupling.uniform_first_moments` |
| 22 | Theorem 1.1, line 92; Sections 4–6 | supplied argument | `InfiniteVolume.periodic_flow` |
| 23 | proofs of Propositions 4.1 and 4.2 | different route | `InfiniteVolume.uniform_hoelder_tail` |
| 24 | Section 5 and the proof of Theorem 1.1 | different route; supplied argument | `InfiniteVolume.spaceTimeHolderNorm_sub_le_of_goodEvent` |
| 25 | proof of Theorem 1.1 | reformulated | `InfiniteVolume.Dynamics.dynamics_of_periodic_flow` |

#### Statements and definitions

1. **(1.3) (`intro:eq-GFF-rigorous`, lines 72–76): the Gaussian free field $`g_L`$.**
   Convention and supplied argument. The paper defines $`g_L`$ as the law of the random Fourier
   series (1.3) but does not define $`\langle n\rangle`$, and it does not specify the order of
   summation or the topology in which the series converges (line 797 indicates that the
   samples are continuous). We take $`\langle n\rangle = (1+n^2)^{1/2}`$ (forced by the use at
   line 865), sum the series along the symmetric partial sums $`|k| \le 2^m`$ over
   $`n = k/L \in L^{-1}\mathbb Z`$, and prove that these partial sums converge almost surely in
   $`C(\mathbb R,\mathbb C)`$ with the compact-open topology. The measure $`g_L`$ is then the law
   of the limit, defined for every real $`L \gt 0`$, and a characterization theorem shows that
   it is the law of the almost-sure limit of these partial sums on any probability space
   carrying the coefficients. (Any other summation with an almost-sure limit in
   $`C(\mathbb R,\mathbb C)`$ has the same limit, since the limit is determined by its Fourier
   coefficients; this remark is not formalized.) The coefficients
   are standard complex Gaussians $`X + iY`$ with $`X, Y \sim N(0,1)`$ independent, so
   $`\mathbb E|g_n|^2 = 2`$ as printed.
   Effect: none on the printed statements. See `InfiniteVolume.gffPartialSum`,
   `InfiniteVolume.gff`, `InfiniteVolume.gff_series_converges_ae` and
   `InfiniteVolume.gff_characterization` in
   [`Frozen/Defs/Gff.lean`](../InfiniteVolume/Frozen/Defs/Gff.lean),
   [`Frozen/GFF/SeriesConverges.lean`](../InfiniteVolume/Frozen/GFF/SeriesConverges.lean) and
   [`Frozen/GFF/Characterization.lean`](../InfiniteVolume/Frozen/GFF/Characterization.lean).

2. **(1.4) (`intro:eq-Gibbs-rigorous`, lines 77–80): the Gibbs measure $`\mu_L`$.**
   Convention. The integral over $`\mathbb T_L`$ is taken over one period $`[0, 2\pi L]`$ with
   Lebesgue measure; $`\mu_L`$ is a measure on $`C(\mathbb R,\mathbb C)`$ (concentrated on
   $`2\pi L`$-periodic functions), and it is a probability measure for every real $`p \gt 1`$ and
   $`L \gt 0`$; the
   normalization $`\mathcal Z_L = \int e^{-V_L}\,\mathrm dg_L`$ is made explicit, and the
   characterization theorem adds $`0 \lt \mathcal Z_L \le 1`$.
   Effect: none on the printed statements. See `InfiniteVolume.gibbsPotential`,
   `InfiniteVolume.gibbs`, `InfiniteVolume.gibbsPM` and `InfiniteVolume.gibbs_characterization`
   in [`Frozen/Defs/Gibbs.lean`](../InfiniteVolume/Frozen/Defs/Gibbs.lean) and
   [`Frozen/Gibbs/Characterization.lean`](../InfiniteVolume/Frozen/Gibbs/Characterization.lean).

3. **Line 81; Lemma 3.14 (`measure:lem-Wasserstein`, line 1047); Proposition 3.11
   (`measure:prop-coupling`, lines 933–943, and line 945): the infinite-volume measure $`\mu`$.**
   Reformulated. The paper calls $`\mu`$ "the unique weak limit" of $`\mu_L`$ and constructs it in
   the weighted space $`\mathcal{CE}^\theta`$ (lines 945–949, 1047). The formalization gives
   $`\mu`$ no standalone definition. It reads "weak limit" as convergence of
   $`\mu_{2^n}`$ to $`\mu`$ in the space of Borel probability measures on $`C(\mathbb R,\mathbb C)`$
   (compact-open topology) with the topology of weak convergence. This is implied by the
   paper's convergence, since $`\mathcal{CE}^\theta`$ embeds continuously into
   $`C(\mathbb R,\mathbb C)`$, and weak limits are unique. Theorem 1.1 takes $`\mu`$ as a variable
   with the hypothesis that $`\mu_{2^n} \to \mu`$; Proposition 3.11 asserts that such a $`\mu`$
   exists, together with the coupling.
   Effect: Theorem 1.1 is stated for every weak limit $`\mu`$ (there is exactly one), and
   Proposition 3.11 also proves its existence. See
   [`Frozen/Main/Dynamics.lean`](../InfiniteVolume/Frozen/Main/Dynamics.lean) and
   [`Frozen/Main/Coupling.lean`](../InfiniteVolume/Frozen/Main/Coupling.lean).

4. **Theorem 1.1 (`intro:thm-dynamics`), line 92; also Propositions 4.1 and 4.2 (lines 1211,
   1222): "the unique global solution of (1.2) with initial data $`u_L(0) = \phi_L`$".**
   Interpretation. The paper does not specify the solution class. We call $`u`$ a global
   $`2\pi L`$-periodic solution with datum $`\phi`$ if $`u`$ is continuous on
   $`\mathbb R \times \mathbb R`$, $`2\pi L`$-periodic in $`x`$, satisfies $`u(0,\cdot) = \phi`$, and
   solves $`i\partial_t u + \partial_x^2 u = |u|^{p-1}u`$ in the sense of space-time
   distributions (tested against smooth compactly supported complex test functions).
   Theorem 1.1 assumes that, for each dyadic $`L`$, $`u_L`$ is almost surely such a solution with
   datum $`\phi_L`$; no measurability of $`u_L`$ is assumed. Existence, uniqueness and invariance
   are a separate theorem, `InfiniteVolume.periodic_flow`: for real $`3 \le p \le 5`$ and every
   real $`L \gt 0`$, (1) such a solution is unique for every datum, (2) there are a Borel set of
   full $`\mu_L`$-measure and a Borel solution map on it, and (3) every time slice of the
   solution map preserves $`\mu_L`$ (see Deviation 22 for its proof).
   Effect: the hypothesis on $`u_L`$ in Theorem 1.1 is the predicate
   `InfiniteVolume.IsPeriodicNLSSolution`. See
   [`Frozen/Defs/IsPeriodicNLSSolution.lean`](../InfiniteVolume/Frozen/Defs/IsPeriodicNLSSolution.lean),
   [`Frozen/Defs/IsDistributionalNLSSolution.lean`](../InfiniteVolume/Frozen/Defs/IsDistributionalNLSSolution.lean)
   and [`Frozen/Main/PeriodicFlow.lean`](../InfiniteVolume/Frozen/Main/PeriodicFlow.lean).

5. **Theorem 1.1 (`intro:thm-dynamics`), lines 92–98: two added conclusions.**
   Strengthened. The formal statement adds that the limit $`u`$ is a measurable random
   continuous function on $`\mathbb R \times \mathbb R`$, and that $`u(0) = \phi`$ almost surely.
   The paper proves the second at line 1811, and its proof says that $`u`$ solves (1.2), which
   contains the initial condition (line 1825), while the statement mentions only (1.1). The
   first makes $`\mathrm{Law}(u(t))`$ meaningful as a push-forward.
   Effect: two extra conjuncts in `InfiniteVolume.invariant_gibbs_dynamics`
   ([`Frozen/Main/Dynamics.lean`](../InfiniteVolume/Frozen/Main/Dynamics.lean)).

6. **Theorem 1.1 (`intro:thm-dynamics`), line 92: dependence of $`C'`$ and $`\eta'`$.**
   Interpretation. The paper says that $`C'`$ and $`\eta'`$ depend "only on $`\alpha, C, \eta`$,
   and $`T`$". Its proof also uses constants that depend on $`p`$ (for example $`A_0`$; line 1689).
   Since $`p`$ is fixed in the theorem, the formal statement lets $`C'`$ and $`\eta'`$ depend on
   $`p`$ as well. They are chosen as functions of $`(\alpha, T)`$ after $`p`$, $`C`$ and $`\eta`$, and
   before $`\mu`$, the probability space and the random data, so they are uniform in
   everything else, as printed.
   Effect: the order of quantifiers in `InfiniteVolume.invariant_gibbs_dynamics`
   ([`Frozen/Main/Dynamics.lean`](../InfiniteVolume/Frozen/Main/Dynamics.lean)).

7. **Theorem 1.1 (`intro:thm-dynamics`, lines 83–99) and Proposition 3.11
   (`measure:prop-coupling`, lines 933–943): form of the random data and of the conclusions.**
   Reformulated. A random continuous function, jointly measurable on
   $`(\Omega \times \mathbb R, \mathcal F \times \mathcal B(\mathbb R))`$ in the paper, is a
   measurable map $`\Omega \to C(\mathbb R,\mathbb C)`$ for the Borel $`\sigma`$-algebra of the
   compact-open topology; for continuous functions the two notions agree. Dyadic $`L \in 2^{\mathbb N_0}`$` is written `$`L = 2^n`$`, `$`n \in \mathbb N = \{0, 1, 2, \dots\}`$. "All compact intervals
   $`I \subseteq \mathbb R`$" is written $`I = [a,b]`$ for all real $`a, b`$. The almost-sure event
   in the convergence statement is one event for all $`\alpha \in [0, 1/2)`$, $`T \ge 1`$ and
   intervals simultaneously. The hypothesis $`\mathrm{Law}(\phi) = \mu`$ is kept as printed,
   although it follows from the other hypotheses. The constants of Proposition 3.11 ("sufficiently
   large and small") are existential; since the estimate becomes weaker as $`C`$ grows and as $`c`$
   and $`\eta`$ decrease, this is equivalent to the printed form (as in Deviation 10). The
   conclusion that $`u`$ solves (1.1) in the sense of space-time distributions holds almost
   surely.
   Effect: none beyond the encoding. See
   [`Frozen/Main/Dynamics.lean`](../InfiniteVolume/Frozen/Main/Dynamics.lean) and
   [`Frozen/Main/Coupling.lean`](../InfiniteVolume/Frozen/Main/Coupling.lean).

8. **(1.6) (`intro:eq-as-convergence-estimate`, lines 93–96); Proposition 4.2
   (`uniform:prop-hoelder`, lines 1221–1226) and Section 5: the mixed norms.**
   Interpretation. The norms $`C^0_t C^\alpha_x`$ and $`C^\alpha_t C^\beta_x`$ are not defined in
   the paper. We read $`\|u\|_{C^0_t C^\alpha_x([-T,T] \times I)}`$ as
   $`\sup_{t \in [-T,T]} \|u(t,\cdot)\|_{C^\alpha(I)}`$, and, in the intermediate results,
   $`C^\alpha_t C^\beta_x(J \times I)`$ as Hölder continuity in $`t \in J`$ with values in
   $`C^\beta(I)`$, with the time seminorm taken over $`0 \lt |t-s| \le 1`$ as in the spatial
   norm of lines 188–191. This matches every use in the paper.
   Effect: the conclusions of Theorem 1.1 use `InfiniteVolume.spaceTimeHolderNorm`
   ([`Frozen/Defs/SpaceTimeHolderNorm.lean`](../InfiniteVolume/Frozen/Defs/SpaceTimeHolderNorm.lean));
   the intermediate results use `InfiniteVolume.mixedHolderNorm`
   ([`LittlewoodPaley/HolderNorm.lean`](../InfiniteVolume/LittlewoodPaley/HolderNorm.lean)).

9. **Lines 180–191 (Section 2.1): the Hölder norms and $`L^\infty`$.**
   Convention. `InfiniteVolume.holderNorm` takes values in $`[0,\infty]`$ (so it is defined for
   every function), with the Hölder seminorm over $`0 \lt |x-y| \le 1`$ as printed. For
   $`\alpha = 0`$ it is $`\sup_{x \in I} |f(x)|`$. For continuous functions on an interval this
   is the essential supremum, as the paper notes at line 188, so it also stands for
   $`\|\cdot\|_{L^\infty([-R,R])}`$ in Theorem 1.3 and for $`\|\cdot\|_{C^0}`$ in (1.5) and
   Proposition 3.11.
   Effect: none. See [`Frozen/Defs/HolderNorm.lean`](../InfiniteVolume/Frozen/Defs/HolderNorm.lean).

10. **Theorem 1.3 (`intro:thm-measure`, lines 144–149; (1.13)).**
    Strengthened. The estimate is stated for every real $`L \ge 10`$, not only for dyadic $`L`$
    (the paper's standing convention from line 72); the constants are existential (the
    estimate is monotone in $`C`$ and $`c`$, so this is equivalent to "sufficiently large and
    small"); $`\lambda`$ is written `t`.
    Effect: `InfiniteVolume.gibbs_tail_estimate` implies the printed statement. See
    [`Frozen/Main/Measures.lean`](../InfiniteVolume/Frozen/Main/Measures.lean).

11. **Lemma 2.7 (`prelim:lem-maximum-tail`, lines 416–426) and Lemma 2.8
    (`prelim:lem-kolmogorov`, lines 446–456).**
    Strengthened and interpretation. Lemma 2.7 is proved without assuming that the $`X_j`$ are
    measurable (probabilities of non-measurable events are outer measures). In Lemma 2.8, a
    "continuous stochastic process taking values in a Banach space" is read as: every path is
    continuous, and each $`X(t)`$ is almost everywhere strongly measurable with values in a real
    Banach space (complex Banach spaces are included). The bound
    "$`\lesssim_{\alpha,\beta} C_{\alpha,\beta} A`$, uniform in $`q`$" is stated as
    $`\le C A`$ with one constant $`C = C(\alpha,\beta)`$ for all $`q \ge 1`$.
    Effect: none on the uses. See
    [`Frozen/Prelim/MaximumTail.lean`](../InfiniteVolume/Frozen/Prelim/MaximumTail.lean) and
    [`Frozen/Prelim/Kolmogorov.lean`](../InfiniteVolume/Frozen/Prelim/Kolmogorov.lean).

12. **Range of the volume parameter in Sections 3–5.**
    Strengthened. The paper takes $`L`$ dyadic (line 72) and states its estimates for
    $`L \ge 10`$, $`L \ge 1`$ (lines 1211, 1222) or $`L \ge 20`$ (Section 5). The definitions make
    sense for every real $`L \gt 0`$, and the formal intermediate results are stated for real
    volumes where this costs nothing: Lemma 3.14 for all real $`1 \le L \le K`$
    (`InfiniteVolume.Coupling.wasserstein_le`), Corollary 3.6 for every real $`L \ge 1`$ instead
    of $`L \ge 10`$ (`InfiniteVolume.Coupling.cor_Ltx_bound`), and Propositions 4.1 and 4.2 for
    every real $`L \ge 10`$.
    Effect: no main statement changes; dyadic volumes are special cases.

13. **Lemma 2.6, Corollary 3.10, Proposition 4.2, Sections 4–5: specialized intermediate
    forms.** Specialized. Results that are not main theorems are formalized in the form their
    consumers need:
    - Sections 4–6 are printed for $`p \gt 1`$ (Section 4) and used for $`3 \le p \le 5`$; their
      formal versions assume $`3 \le p \le 5`$, the range of Theorem 1.1 and of the periodic
      flow (Deviation 22).
    - Section 5 is stated deterministically: the solutions are continuous periodic
      distributional solutions on the good event (Definition 5.1), with no assumption on
      their laws. In particular the time reversal at line 1710 needs no invariance of the
      measures under conjugation (and is not used; see Deviation 24).
    - Proposition 4.2 and Corollary 3.10 are formalized at $`\beta = 0`$ only, i.e. for
      $`C^\alpha_t C^0_x`$ with $`\alpha \lt 1/4`$ (`InfiniteVolume.uniform_hoelder_tail`); the
      spatial Hölder bounds needed in Theorem 1.1 come deterministically from the good event.
    - Lemma 2.6 (commutator estimate, lines 389–395) is formalized for differentiable $`Q`$
      rather than locally absolutely continuous $`Q`$.
    - The space $`\mathcal{CE}^\theta`$ (lines 946–949) is not formalized as a space: its
      norm is a $`[0,\infty]`$-valued functional on all functions, and the Wasserstein
      distance of (3.38) is defined with it for laws on $`C(\mathbb R,\mathbb C)`$
      (`InfiniteVolume.Coupling.ceNorm`).

    Effect: none on the main statements.

#### Proof routes and supplied arguments

14. **Proposition 3.1 (`measure:prop-moments`, Hairer–Steele estimate, lines 497–502; proof
    lines 504–653).** Different route. The paper bounds the normalizing constant of the tilted
    measure $`\nu_L`$ of (3.2) by stochastic quantization: the Langevin dynamics (3.5) of
    $`\nu_L`$, Lemma 3.2 (with the maximum principle of [MW20a, Theorem 4.2]) and Lemma 3.3.
    The formal proof instead notes that for $`0 \le \beta \lt 1/(p+1)`$ the measure $`\nu_L`$ is
    again a Gibbs measure with an even convex potential relative to $`g_L`$, so the
    Brascamp–Lieb inequality (Lemma 3.9) bounds
    $`\int \|\phi\|_{L^{p+1}([-1,1])}^{p+1}\,\mathrm d\nu_L`$ uniformly in $`L`$; Markov's
    inequality then gives $`\nu_L(\|\phi\|_{L^{p+1}([-1,1])}^{p+1} \le 2M) \ge 1/2`$, and the
    final step of the paper (lines 643–652) applies with this event. The estimate is proved
    on every window $`[x_0-1, x_0+1]`$ directly (the form used at line 716), without
    translation invariance.
    Effect: Theorem 1.3 is proved without stochastic quantization and without the dynamics
    of $`\nu_L`$. See `InfiniteVolume.lintegral_exp_window_gibbs_le` in
    [`Measure/Moments.lean`](../InfiniteVolume/Measure/Moments.lean).

15. **Lemma 3.9 (`measure:lem-brascamp-lieb`, lines 769–797).**
    Supplied argument and different route. The paper cites [BL76, Theorem 5.1] and derives
    (3.23) by a power series. The formalization proves the comparison
    $`\int \Psi(|f|)\,\mathrm d\mu \le \int \Psi(|f|)\,\mathrm dg`$ for every non-decreasing
    $`\Psi`$ and every real linear $`f`$ directly, from the Prékopa–Leindler inequality (the
    marginal of $`f`$ under $`\mu`$ is symmetric and log-concave relative to the Gaussian one) and
    a one-dimensional Chebyshev inequality; (3.22) and (3.23) are special cases. Complex linear
    observables are handled by splitting into real and imaginary parts, at the cost of a
    constant factor, instead of the angular average of lines 787–792. The passage from the
    Fourier truncations to the field (lines 793–797) is done along the dyadic partial sums of
    (1.3), approximating the observable as well (Fatou's lemma), so that it covers point
    evaluations $`\phi(x)`$, which Deviation 14 needs, and not only frequency-localized
    observables.
    Effect: none on the statements. See `InfiniteVolume.lintegral_comparison_even_convex`
    ([`Convex/BrascampLieb.lean`](../InfiniteVolume/Convex/BrascampLieb.lean)),
    and `InfiniteVolume.lintegral_gff_comparison`
    ([`Measure/FieldComparison.lean`](../InfiniteVolume/Measure/FieldComparison.lean)). The matrix form
    of the comparison, `InfiniteVolume.brascamp_lieb_lintegral`
    ([`Convex/BrascampLiebMatrix.lean`](../InfiniteVolume/Convex/BrascampLiebMatrix.lean)), is also
    formalized but not used by the main results.

16. **Lemma 2.1 (`prelim:lem-bernstein`, lines 214–219), Corollary 2.3
    (`prelim:cor-PN-sup`, lines 283–290), Lemma 2.4 (`prelim:lem-local-constancy`,
    lines 302–307), and their uses at lines 701–706 and 1773–1780.**
    Supplied argument and different route. Lemma 2.1 has $`P_{\le N}\phi`$ on the right-hand side, while the proof of
    Lemma 3.5 (lines 701–706) uses the bound with $`\phi`$ itself on the right-hand side. The
    formalization proves the local Bernstein estimate in this kernel form, with $`\phi`$ on the
    right (`InfiniteVolume.norm_lowPass_le_local`,
    [`LittlewoodPaley/Bernstein.lean`](../InfiniteVolume/LittlewoodPaley/Bernstein.lean)), and
    uses it at line 704. At lines 1776–1778, where Lemmas 2.1 and 2.2 are applied to
    $`P_{\le N}(u_L - u_{L/2})`$, the source form is derived from the kernel form with the
    fattened projection $`P_{\le 2N}`$ and the identity $`P_{\le 2N}P_{\le N} = P_{\le N}`$
    (`InfiniteVolume.lowPass_lowPass_of_le`). Lemma 2.4 is proved from a difference-quotient
    bound of the Littlewood–Paley kernel instead of a bound on $`\partial_x P_N\phi`$, and
    Corollary 2.3 directly from the slowly varying logarithmic weight, without the dyadic
    reduction.
    Effect: none on the statements.

17. **Corollary 3.4 (`measure:cor-crude`, lines 657–662), Lemma 3.8 (`measure:lem-Gaussian`,
    lines 758–764), Corollary 3.10 (`measure:cor-Gaussian`, lines 883–902), and spatial
    translation invariance.**
    Different route and supplied argument. Corollary 3.4 is proved by a countable union bound
    over unit windows. In the proof of Lemma 3.8, the exponential moment of $`P_N\phi(x)`$ is
    bounded at every point $`x`$ directly (the variance bound is uniform in $`x`$), without
    translation invariance. For (3.31) at $`\beta = 0`$, the formalization writes
    $`\Delta P_N = \Delta P_{\le 4N} P_N`$ and combines the localized kernel bound with (3.30),
    instead of repeating the variance argument with an extra factor $`|n|^4`$ (line 901);
    the reduction to $`\beta = 0`$ at line 894 is not needed because only $`\beta = 0`$ is used
    (Deviation 13). The spatial translation invariance of $`\mu_L`$, used in the paper without
    proof (for example at lines 679, 747, 1240), is proved where it is still needed
    (`InfiniteVolume.map_translate_gibbs`,
    [`Measure/Translation.lean`](../InfiniteVolume/Measure/Translation.lean)).
    Effect: none on the statements.

18. **Proposition 3.11 (`measure:prop-coupling`, lines 933–943; proof lines 1201–1203).**
    Different route. The paper derives the coupling from the quantitative Skorokhod
    representation theorem (Proposition A.1), checking its hypotheses with Lemmas 3.8, 3.13
    and 3.14. The formal proof uses only the Wasserstein estimate (3.39) of Lemma 3.14 (with
    $`\theta = 1/4`$): it takes near-optimal couplings of $`\mu_{2^{n+1}}`$ and $`\mu_{2^n}`$,
    glues them into one dyadic chain $`(\phi_{2^n})_n`$ on a single probability space
    (disintegration and the Ionescu-Tulcea construction), shows that the chain converges
    almost surely in $`C(\mathbb R,\mathbb C)`$ with
    $`\mathbb E\|\phi - \phi_{2^n}\|_{\mathcal{CE}^{1/4}} \le C e^{-c 2^n}`$, identifies the law
    of the limit as the weak limit $`\mu`$ (which proves its existence, Deviation 3), and
    obtains the tail bound of Proposition 3.11 from
    $`\sup_{[-R,R]}|f| \le e^{R/4}\|f\|_{\mathcal{CE}^{1/4}}`$ and Markov's inequality. Neither
    Proposition A.1, nor Lemma 3.13, nor the completeness of the Wasserstein space is used.
    Effect: none on the statement. See `InfiniteVolume.Coupling.exists_dyadic_coupling_chain`,
    `InfiniteVolume.Coupling.coupling_tail_of_ceNorm` and
    `InfiniteVolume.Coupling.tendsto_gibbsPM_of_ae_tendsto` in
    [`Coupling/Limit.lean`](../InfiniteVolume/Coupling/Limit.lean).

19. **Lemma 3.14 (`measure:lem-Wasserstein`, lines 1042–1051) and Corollary 3.6
    (`measure:cor-Ltx-bound`, lines 736–752): the stochastic heat equation.**
    Supplied argument. The proofs use the Langevin dynamics (3.5) with $`\beta = 0`$ on
    $`\mathbb T_L`$: its well-posedness, its Markov property, and the invariance of $`\mu_L`$
    under it (lines 747, 1065–1072; also in the proof of Lemma 3.13, line 981, which is not
    formalized). The paper asserts these without proof or reference.
    The formalization follows the paper's Langevin argument and supplies these inputs; the
    written argument is [`docs/notes/stochastic-heat-langevin.md`](notes/stochastic-heat-langevin.md)
    (Theorems S and S9). It builds one complex space-time white noise for all volumes, solves
    the equation in mild form for every continuous periodic datum and every noise path,
    proves the Markov property, and proves the invariance of $`\mu_L`$ by finite-dimensional
    Galerkin approximations (invariance by a Gaussian momentum-refresh argument) and an $`L^2`$
    comparison of the limits.
    Effect: none on the statements. See `InfiniteVolume.Stochastic.gibbs_invariant_she`
    ([`Stochastic/Galerkin/Invariance.lean`](../InfiniteVolume/Stochastic/Galerkin/Invariance.lean)),
    `InfiniteVolume.Stochastic.sheKernel_add` and
    `InfiniteVolume.Stochastic.IsIsonormalPair.condExp_sheSol`
    ([`Stochastic/Markov.lean`](../InfiniteVolume/Stochastic/Markov.lean)).

20. **Lemma 3.2 (`measure:lem-pointwise`, lines 538–583) at $`\beta = 0`$, and (3.45)–(3.47)
    in the proof of Lemma 3.14 (lines 1086–1106).**
    Different route. The paper derives differential inequalities for $`|\varphi_L|^2`$
    (lines 561–570) and for $`\chi_{K,L}`$ ((3.45)–(3.46)) by classical calculus. For Lemma 3.2
    it then applies the maximum principle of [MW20a, Theorem 4.2] (line 572); for
    $`\chi_{K,L}`$ it integrates (3.46) using the positivity of the heat kernel, which gives
    (3.47) (lines 1103–1106). The formal proof works with the mild
    solutions directly: the bound of Lemma 3.2 at $`\beta = 0`$ follows from an explicit
    barrier for the mild remainder (Corollary S5.3 of the stochastic heat note), and the
    inequality (3.47) (with $`C = 2`$) follows from a Kato-type inequality for mild
    solutions, proved by mollifying in $`x`$ only (Lemmas S2.7 and S6.7 of the note), together
    with the monotonicity of $`z \mapsto |z|^{p-1}z`$. The cited maximum principle is not used,
    and Lemma 3.2 is needed only at $`\beta = 0`$ (Deviation 14).
    Effect: none on the statements of Lemma 3.2 (at $`\beta = 0`$), Corollary 3.6 or
    Lemma 3.14. See `InfiniteVolume.Stochastic.shePsi_interior_bound`
    ([`Stochastic/Barrier.lean`](../InfiniteVolume/Stochastic/Barrier.lean)),
    `InfiniteVolume.Stochastic.kato_duhamel`
    ([`Stochastic/KatoDuhamel.lean`](../InfiniteVolume/Stochastic/KatoDuhamel.lean)) and
    `InfiniteVolume.Stochastic.sync_duhamel_ineq`
    ([`Stochastic/SyncCoupling.lean`](../InfiniteVolume/Stochastic/SyncCoupling.lean)).

21. **Proof of Lemma 3.14, line 1060: first moments for the volumes $`L \lt 10`$.**
    Different route. The paper bounds the first moments in $`\mathcal{CE}^\theta`$ of the
    finitely many dyadic $`\mu_L`$ with $`L \lt 10`$ by comparing their densities with the
    Gaussian measures. The formal proof obtains them, like those for $`L \ge 10`$, from
    Corollary 3.6, which it proves for every $`L \ge 1`$ (Deviation 12).
    Effect: none on the statement. See `InfiniteVolume.Coupling.uniform_first_moments` in
    [`Coupling/Moments.lean`](../InfiniteVolume/Coupling/Moments.lean).

22. **Theorem 1.1, line 92, and Sections 4–6 (lines 1207, 1240, 1285, 1331, 1829): the
    periodic flow.** Supplied argument. The paper uses, for each dyadic $`L`$, global
    solutions of the $`2\pi L`$-periodic problem for $`\mu_L`$-almost every datum and the
    invariance of $`\mu_L`$ under the flow, citing [Bou94, Bou96] for invariance (lines 58, 1207). Theorem 1.1
    covers every real $`3 \le p \le 5`$, where the nonlinearity $`|u|^{p-1}u`$ is not polynomial
    in general. The formalization proves these facts itself, as
    `InfiniteVolume.periodic_flow` (Deviation 4), for every real $`3 \le p \le 5`$ and every
    real $`L \gt 0`$. The written argument is
    [`docs/notes/periodic-flow-strichartz.md`](notes/periodic-flow-strichartz.md)
    (Theorem P): an $`L^4`$ Strichartz estimate on $`\mathbb T_L`$ by counting, an
    $`L^8_t L^\infty_x`$ estimate from $`H^\sigma`$ with $`3/8 \lt \sigma \lt 1/2`$, nonlinear
    estimates in physical space, local well-posedness by Picard iteration, Bourgain's
    globalization with Galerkin-truncated Hamiltonian flows and their invariant Gibbs
    measures, invariance at the level of Fourier coefficients, joint continuity in $`(t,x)`$,
    and uniqueness among continuous periodic distributional solutions by Gronwall's
    inequality in $`L^2(\mathbb T_L)`$. The Lean proof differs from the note in four places:
    Lemma 12.1 of the note (laws are determined by the Fourier coefficients) is proved with
    the Lusin–Souslin theorem (`InfiniteVolume.Periodic.eq_of_map_coeffVec_eq`); in
    Lemma 6.1(b) of the note the divergence of the Galerkin vector field is computed directly, so the
    Hamiltonian is shown to be $`C^1`$ only (the clause "$`H_N \in C^2`$" is not formalized);
    the global Galerkin flow is obtained from mass conservation rather than a general
    continuation theory (`InfiniteVolume.odeFlow_spec`,
    [`ODE/GlobalFlow.lean`](../InfiniteVolume/ODE/GlobalFlow.lean)); and two routine facts the note uses
    without proof are proved: $`P_N f \to f`$ in $`H^\sigma`$ (`InfiniteVolume.Periodic.tendsto_hproj`)
    and the patching of local representatives in Definition 5.1 of the note.
    Effect: none on the printed statements; `InfiniteVolume.periodic_flow` is the only input
    of Theorem 1.1 about the periodic problem. See
    [`Frozen/Main/PeriodicFlow.lean`](../InfiniteVolume/Frozen/Main/PeriodicFlow.lean) and
    the modules in [`Periodic/`](../InfiniteVolume/Periodic/).

23. **Proofs of Proposition 4.1 (`uniform:prop-linfty`, lines 1209–1215) and Proposition 4.2
    (`uniform:prop-hoelder`, lines 1221–1315).**
    Different route. The paper uses the invariance of the law of $`u_L`$ under space-time
    translations (line 1240), which needs the flow property and a measurable solution map
    in addition to the invariance of $`\mu_L`$. The formal proof does not use this: it works on
    every box $`[t_0, t_0+1] \times [x_0-1, x_0+1]`$ directly, using only that each time slice
    of the flow preserves $`\mu_L`$ and that $`\mu_L`$ is invariant under spatial translations
    (Deviation 17). It
    applies Kolmogorov's theorem (Lemma 2.8) directly to $`\tau \mapsto u_L(t_0+\tau)`$ with
    values in $`C([x_0-1, x_0+1])`$, without finite Fourier sums or a frequency limit, and it
    bounds the moment of the nonlinear term (lines 1295–1300) by the localized kernel bound,
    Minkowski's inequality and Theorem 1.3 at $`R = 10`$, without the weighted $`L^1`$
    remainder.
    Effect: none on the statements (in the specialized forms of Deviation 13). See
    `InfiniteVolume.moment_box_le` and `InfiniteVolume.uniform_hoelder_tail`
    ([`Uniform/Holder.lean`](../InfiniteVolume/Uniform/Holder.lean)) and
    `InfiniteVolume.uniform_linfty_tail` ([`Uniform/Linfty.lean`](../InfiniteVolume/Uniform/Linfty.lean)).

24. **Section 5 (Lemmas 5.2, 5.3, 5.5, Proposition 5.4) and the proof of Theorem 1.1
    (lines 1688–1811).** Different route and supplied argument.
    - Lemma 5.2 (`difference:lem-probability-good`, lines 1369–1445): between grid times the
      paper interpolates the high-frequency bounds with a $`C^a_t C^b_x`$ bound,
      $`b = 1/2 - \delta/2`$ (lines 1404–1417). Since Proposition 4.2 is formalized only at
      $`\beta = 0`$ (Deviation 13), the formal proof uses the $`C^a_t C^0_x`$ bound and the
      boundedness of $`P_{\gt N}`$ on fattened windows, and a finer time grid absorbs the lost
      factor $`N^{-b}`$ (`InfiniteVolume.prob_not_goodEvent_le`,
      [`Difference/Probability.lean`](../InfiniteVolume/Difference/Probability.lean)).
    - Lemma 5.3 (`difference:lem-good-consequences`, lines 1449–1474): the fourth and fifth
      estimates use a $`C^{1/2-\delta}_x`$ bound for $`u_L`$ and $`u_{L/2}`$ that Definition 5.1
      does not state. The formalization supplies it from the frequency decay of the good
      event (split $`|u(x)-u(y)|`$ at $`N \sim |x-y|^{-1}`$; the local "frequency decay implies
      Hölder" direction of Littlewood–Paley theory), and uses local log-weighted forms of
      the estimates of Lemma 2.2 (`InfiniteVolume.holderNorm_le_of_highPass_decay`,
      [`LittlewoodPaley/HolderEstimates.lean`](../InfiniteVolume/LittlewoodPaley/HolderEstimates.lean)).
    - Proposition 5.4 (`difference:prop-main`), lines 1564–1576: the bound used for
      $`Q^\pm`$ there is pointwise, for $`Q^\pm`$ itself, while (5.11) bounds
      $`P_{\le N}Q^\pm`$; the formal proof takes the pointwise bound directly from
      $`|Q^\pm| \lesssim |u_L|^{p-1} + |u_{L/2}|^{p-1}`$ and the good event, as at line 1464
      ([`Difference/MassEstimate.lean`](../InfiniteVolume/Difference/MassEstimate.lean)).
    - Proposition 5.4 is proved on both time directions, and Lemma 5.5 is run on
      $`[-T, T]`$ with a time grid from $`0`$ to the target time, so the conjugate time reversal
      at line 1710 is not used (`InfiniteVolume.weightedMass_iterated_le`,
      [`Difference/Iterated.lean`](../InfiniteVolume/Difference/Iterated.lean);
      `InfiniteVolume.spaceTimeHolderNorm_sub_le_of_goodEvent`,
      [`Dynamics/Deterministic.lean`](../InfiniteVolume/Dynamics/Deterministic.lean)).
    - Lines 1776–1778: see Deviation 16.

    Effect: none on the statements.

25. **Proof of Theorem 1.1 (lines 1688–1834): assembly.** Reformulated. Sections 4–6 use only
    what `InfiniteVolume.periodic_flow` provides: a Borel solution map, defined
    $`\mu_L`$-almost everywhere, whose time slices preserve $`\mu_L`$. The proof first proves
    Theorem 1.1 for the solutions given by this map, then identifies the $`u_L`$ of the
    hypothesis with them almost surely by uniqueness (Deviation 4). The invariance step
    (lines 1825–1833) is carried out directly in $`C(\mathbb R,\mathbb C)`$: $`u_L(t)`$ has law
    $`\mu_L`$, converges almost surely to $`u(t)`$, and $`\mu_L \to \mu`$ weakly, so
    $`\mathrm{Law}(u(t)) = \mu`$, without restricting to compact intervals.
    Effect: none on the statement. See `InfiniteVolume.Dynamics.dynamics_of_periodic_flow`
    ([`Dynamics/Conditional.lean`](../InfiniteVolume/Dynamics/Conditional.lean)) and
    `InfiniteVolume.map_eq_of_tendsto_ae`
    ([`Dynamics/Limit.lean`](../InfiniteVolume/Dynamics/Limit.lean)).

## The formal proof route in brief

- **Theorem 1.3** follows the paper (Lemmas 3.5 and 3.8 and their assembly), except that
  Proposition 3.1 is proved by the Brascamp–Lieb inequality instead of stochastic
  quantization (Deviations 14, 15).
- **Proposition 3.11** follows the paper's Langevin proof of Lemma 3.14, with the stochastic
  heat equation constructed and analysed in the formalization (Deviations 19–21), and
  replaces the quantitative Skorokhod theorem by a glued chain of couplings (Deviation 18).
- **Theorem 1.1** follows Sections 4–6 of the paper, with the periodic flow supplied
  (Deviation 22) and the local changes of Deviations 13, 16, 17 and 23–25.

## Outside the scope

Not formalized: Appendix A (the quantitative Skorokhod theorem, Proposition A.1) and
Lemma 3.13, which the route of Deviation 18 does not need; the tilted Langevin dynamics of
$`\nu_L`$ for $`\beta \gt 0`$ (Lemmas 3.2 and 3.3 for $`\beta \gt 0`$), which Deviation 14 avoids;
Remark 6.1 (the qualitative variant of Theorem 1.1); the exponents $`1 \lt p \lt 3`$ in
Theorem 1.1, which the paper also excludes (line 101); and the heuristic discussion of the
introduction (lines 115–140).

## Supplementary notes

Two arguments that the paper takes from elsewhere or leaves implicit are written out in
`docs/notes/` and formalized:

- [`docs/notes/periodic-flow-strichartz.md`](notes/periodic-flow-strichartz.md): the
  periodic flow for real $`3 \le p \le 5`$ (Deviation 22);
- [`docs/notes/stochastic-heat-langevin.md`](notes/stochastic-heat-langevin.md): the
  stochastic heat equation with $`\beta = 0`$ and the stochastic inputs of Lemma 3.14
  (Deviations 19–21).

Results cited in the paper ([Bou94], [Bou96], [BL76], [MW20a] and others) are not used as
assumptions: where the formal proof needs one, it is proved (Deviations 15, 19, 20, 22).
