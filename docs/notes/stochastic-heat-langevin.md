# The stochastic heat (Langevin) equation for $`\beta=0`$ on $`\mathbb T_L`$: construction, Markov property, invariance of $`\mu_L`$, and the stochastic inputs of the coupling

A supplementary argument written for the Lean formalization of B. Bringmann and G. Staffilani,
*Invariant Gibbs measures for the one-dimensional quintic nonlinear Schrödinger equation in
infinite volume* (manuscript dated 2026-11-11), and approved by Bjoern Bringmann. Line numbers "L…" and
"tex L…" refer to the LaTeX source
[`sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`](../../sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex),
and "(eq-…)" (also "(measure:eq-…)") is the equation with the LaTeX label `measure:eq-…` there; for
example (eq-psiL) is (3.5), and (eq-Wasser-6), (eq-Wasser-7) are (3.45), (3.46).

**What it proves.** Theorem S (§0.1) collects the properties of the stochastic heat (Langevin)
equation (eq-psiL) with $`\beta=0`$ on $`\mathbb T_M`$, driven by one complex space-time white noise for all
volumes, that the paper uses: the noise and the linear object, with bounds uniform in $`M\ge1`$; global
well-posedness of the mild equation for every continuous periodic datum and every noise path; the
pointwise bound of Lemma 3.2 at $`\beta=0`$; the Markov property; the stationarity of path windows; and
the synchronous coupling of two volumes with the Duhamel inequality used in the proof of
Lemma 3.14. Theorem S9 (§9) proves the invariance $`\mu_LP^L_t=\mu_L`$ of the Gibbs measure for every
real $`p\gt 1`$ and $`L\gt 0`$, by finite-dimensional Galerkin approximations (whose invariance is proved
by a Gaussian momentum-refresh argument) and an $`L^2`$ comparison of the limits.

**Where the paper relies on it.** Corollary 3.6 (`measure:cor-Ltx-bound`, L736–752) and Lemma 3.14
(`measure:lem-Wasserstein`, L1042–1051) use the Langevin dynamics (3.5) with $`\beta=0`$: its
well-posedness, its Markov property and the invariance of $`\mu_L`$ under it (L747, L981, L1065–1072),
which the paper asserts without proof or reference, and Lemma 3.2 (`measure:lem-pointwise`) at
$`\beta=0`$, proved with the maximum principle of [MW20a, Theorem 4.2]. The formalization uses these
results in the proof of Proposition 3.11 (Deviation 18). See Deviations 19–21 of
[`docs/ERRATA-AND-DEVIATIONS.md`](../ERRATA-AND-DEVIATIONS.md). Where this note supplies the
conclusions of the paper's proofs by a different route (Corollary S5.3 for Lemma 3.2 at $`\beta=0`$;
Lemma S6.7 for the inequality at L1103–1106), this is Deviation 20 (§B.1).

**Structure.** Part I (§§1–6, Appendices A–D) constructs the noise, the heat semigroup, the linear
object and the solution map, and proves the Markov property, the stationarity and the coupling.
Part II (§§7–9, §§II.0 and II.A–II.D) proves Theorem S9. Part I uses Part II only through Theorem S9;
Part II uses Part I only through the statements [R1]–[R5] of §II.D. Facts from the companion note
[`docs/notes/periodic-flow-strichartz.md`](periodic-flow-strichartz.md) are cited with the prefix PF.

**Lean.** §§1–6 are formalized in [`InfiniteVolume/Stochastic/`](../../InfiniteVolume/Stochastic/),
§7 in its subdirectory `Langevin/` and §§8–9 in `Galerkin/`, with probabilistic infrastructure in
[`InfiniteVolume/Probability/`](../../InfiniteVolume/Probability/); §C.4 lists the declarations. The
main ones are `InfiniteVolume.Stochastic.gibbs_invariant_she` (Theorem S9),
`InfiniteVolume.Stochastic.IsIsonormalPair.map_timeSlice_sheSol_gibbs` (Corollary S9.6),
`InfiniteVolume.Stochastic.sheKernel` (the kernels $`P^M_t`$), `InfiniteVolume.Stochastic.shePsi_interior_bound`
(Corollary S5.3), `InfiniteVolume.Stochastic.kato_duhamel` (Lemma S2.7) and
`InfiniteVolume.Stochastic.sync_duhamel_ineq` (Lemma S6.7). The Lean proof differs from the text in
two places, with the same statements: in Lemma S3.4(c), `gaussian_chaining` uses neighbours within
three meshes instead of two (any factor $`\ge2`$ works); and in Proposition S9.5,
`tendstoInMeasure_galSlice_coeff` concludes convergence in probability by the subsequence criterion
(almost-sure convergence along subsequences) instead of the Markov split of the text.

---

## Contents

The note is split into 5 pages, because GitHub stops rendering mathematics after about 1,300
formulas on one page. Section, theorem and equation numbers are those of the whole note.

- [Part 1](stochastic-heat-langevin-1.md): Part I: noise, linear object, solution theory, barrier, Markov property, stationarity, coupling; 0. Overview; 1. Conventions, standard facts, and the noise; 2. The massive heat semigroup
- [Part 2](stochastic-heat-langevin-2.md): 3. The linear object; 4. The random PDE for the remainder; 5. The local barrier: the pointwise estimate for $`\beta=0`$
- [Part 3](stochastic-heat-langevin-3.md): 6. The solution map: measurability, Markov property, stationarity, synchronous coupling; Part II: finite-dimensional Langevin invariance and the Galerkin limit; II.0 Conventions and standard facts of Part II
- [Part 4](stochastic-heat-langevin-4.md): 7. Finite-dimensional Langevin dynamics; 8. The Galerkin stochastic heat equation
- [Part 5](stochastic-heat-langevin-5.md): 9. The limit $`N\to\infty`$ at fixed $`L`$, and Theorem S9; Appendices; A. Constants and their dependence (Part I); B. Remarks on the argument and on the paper; C. Formalization notes; D. Interface with Part II; II.A Constants and their dependence (Part II); II.B Remarks on Part II; II.C Formalization notes (Part II); II.D Required from Part I
