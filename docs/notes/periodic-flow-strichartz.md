# The periodic flow for real $`p\in[3,5]`$: a Strichartz-route proof

A supplementary argument written for the Lean formalization of B. Bringmann and G. Staffilani,
*Invariant Gibbs measures for the one-dimensional quintic nonlinear Schrödinger equation in
infinite volume* (manuscript dated 2026-11-11), and approved by Bjoern Bringmann. "tex line(s)" refers
to the LaTeX source
[`sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`](../../sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex)
(definitions (1.2)–(1.4) at tex lines 72–80).

**What it proves.** Theorem P (§0.1): for real $`3\le p\le5`$ and every real $`L\gt 0`$, continuous
$`2\pi L`$-periodic distributional solutions of $`i\partial_tu+\partial_x^2u=|u|^{p-1}u`$ are unique;
there is a Borel solution map, defined on a Borel set of full $`\mu_L`$-measure; and every time
slice of this map preserves the Gibbs measure $`\mu_L`$.

**Where the paper relies on it.** Theorem 1.1 (`intro:thm-dynamics`, tex line 92) speaks of "the
unique global solution" $`u_L`$ of the $`2\pi L`$-periodic problem with datum $`\phi_L`$, and Sections 4–6
(tex lines 1205–1340; e.g. lines 1207, 1240, 1285, 1331, 1829) use these solutions and the
invariance of $`\mu_L`$ under the flow, citing [Bou94, Bou96] for the invariance. For real
$`3\le p\le5`$ the nonlinearity $`|u|^{p-1}u`$ is in general not polynomial; this note supplies the
argument. See Deviations 4 and 22 of
[`docs/ERRATA-AND-DEVIATIONS.md`](../ERRATA-AND-DEVIATIONS.md).

**Lean.** Theorem P is `InfiniteVolume.periodic_flow`
([`Frozen/Main/PeriodicFlow.lean`](../../InfiniteVolume/Frozen/Main/PeriodicFlow.lean)); its solution
predicate is `InfiniteVolume.IsPeriodicNLSSolution`. The proof is in
[`InfiniteVolume/Periodic/`](../../InfiniteVolume/Periodic/), with the finite-dimensional ODE results
of interface I5 in [`InfiniteVolume/ODE/`](../../InfiniteVolume/ODE/) and the block lemma I7 in
[`Probability/RandomBlocks.lean`](../../InfiniteVolume/Probability/RandomBlocks.lean); §15.3 lists the
declarations for the main results. The Lean proof differs from this note in four places
(Deviation 22): Lemma 12.1 is proved with the Lusin–Souslin theorem
(`InfiniteVolume.Periodic.eq_of_map_coeffVec_eq`); in Lemma 6.1(b) the divergence of the Galerkin
vector field is computed directly, so the Hamiltonian is shown to be $`C^1`$ only (the clause
"$`H_N\in C^2`$" is not formalized); the global Galerkin flow is obtained from mass conservation
(`InfiniteVolume.odeFlow_spec`); and two routine facts used here without proof are proved:
$`P_Nf\to f`$ in $`H^\sigma`$ (`InfiniteVolume.Periodic.tendsto_hproj`) and the patching of local
representatives in Definition 5.1.

---

## Contents

The note is split into 3 pages, because GitHub stops rendering mathematics after about 1,300
formulas on one page. Section, theorem and equation numbers are those of the whole note.

- [Part 1](periodic-flow-strichartz-1.md): 0. Overview; 1. Conventions, the free field, and standard facts; 2. Harmonic analysis on $`\mathbb T_L`$; 3. Strichartz estimates and the space $`Y(I)`$
- [Part 2](periodic-flow-strichartz-2.md): 4. Nonlinear estimates in physical space; 5. Local theory, uniqueness in $`Y`$, stability, Galerkin convergence; 6. The truncated dynamics; 7. The measures; 8. Bourgain's globalization; 9. Invariance of the Fourier-coefficient laws
- [Part 3](periodic-flow-strichartz-3.md): 10. Joint continuity and the distributional equation; 11. Uniqueness among continuous periodic solutions; 12. Measurability and proof of Theorem P; 13. Constants and their dependence; 14. Remarks (collected); 15. Formalization notes
