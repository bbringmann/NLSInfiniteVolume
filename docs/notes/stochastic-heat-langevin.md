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

# Part I: noise, linear object, solution theory, barrier, Markov property, stationarity, coupling

## 0. Overview

### 0.1 Target theorem

Throughout, $`p\gt 1`$ is real (all of it: the formal Proposition 3.11, `InfiniteVolume.exists_gibbs_coupling`, assumes `1 < p`). For $`M\gt 0`$,
$`\mathbb T_M=\mathbb R/2\pi M\mathbb Z`$, $`C_{{\rm per},M}\subseteq C(\mathbb R;\mathbb C)`$ is the closed set of
continuous $`2\pi M`$-periodic functions, and $`\mu_M`$ is the Gibbs measure of L72–80 (the measure
`InfiniteVolume.gibbs p M` on $`C(\mathbb R;\mathbb C)`$, concentrated on $`C_{{\rm per},M}`$). $`\mathcal Z_M`$ is the space of continuous
$`z:[0,\infty)\times\mathbb R\to\mathbb C`$ that are $`2\pi M`$-periodic in $`x`$ and vanish at $`t=0`$, and $`\mathcal P_M`$ the
space of continuous $`\psi:[0,\infty)\times\mathbb R\to\mathbb C`$ that are $`2\pi M`$-periodic in $`x`$ (both with the compact-open
topology; Polish). $`F(z)=|z|^{p-1}z`$, and $`e^{t(\Delta-b)}`$ is the whole-line semigroup with kernel
$`e^{-bt}(4\pi t)^{-1/2}e^{-x^2/4t}`$; on periodic functions it is the periodic semigroup of the paper (Lemma S2.3).

> **Theorem S (the stochastic-heat inputs of the formal proof of Proposition 3.11, `measure:prop-coupling`).** Let
> $`(\Omega,\mathcal F,\mathbb P)`$ carry an isonormal pair $`W=(W_1,W_2)`$ on $`H=L^2((0,\infty)\times\mathbb R;\mathbb R)`$
> (Definition S1.1; one common noise for all volumes), and, where stated, a random initial datum independent of
> $`\sigma(W)`$. For $`M\gt 0`$ let $`\zeta_M`$ be the $`2\pi M`$-periodic complex noise of Definition S1.6, $`z_M=z_M[W]\in \mathcal Z_M`$ the
> linear object of Definition S3.5, and $`\Psi_M:C_{{\rm per},M}\times \mathcal Z_M\to\mathcal P_M`$ the solution map of Theorem S4.5.
>
> **(S-N) Noise** [L521–526, L1067–1071]. $`\zeta_M`$ is a
> $`2\pi M`$-periodic complex space-time white noise on $`(0,\infty)\times\mathbb T_M`$ whose real and imaginary parts are
> independent real white noises of unit intensity; its law is invariant under spatial translations and forward time
> shifts; for $`K\ge L`$, $`\zeta_K`$ and $`\zeta_L`$ agree with $`\zeta`$ on $`(0,\infty)\times[-\pi L,\pi L]`$ (Lemma S1.7).
>
> **(S-I) Isometry and kernel representation** [the Itô isometry and the Gaussian tail of the heat kernel used at
> L605, L1156–1166, L1172–1178, and the noise part of the interior estimate at L1162–1171 in the proof of Lemma 3.14
> (its Sobolev step remains the paper's)].
> $`\mathbb E|\zeta(h)|^2=2\|h\|_H^2`$ for real $`h`$; $`z_M(t,x)=\sqrt2\,\zeta(k^M_{t,x})`$ a.s. for every $`(t,x)`$, with
> $`k^M_{t,x}(r,y)=\mathbf 1_{0\lt r\lt t}\mathbf 1_{[-\pi M,\pi M)}(y)H^M_{t-r}(x,y)`$; for $`K\ge L`$, $`z_K-z_L`$ is the field of L1156–1161
> (Lemma S1.2, Theorem S3.6, Proposition S6.6); for $`K\ge L\ge10`$ its derivatives on $`[0,T]\times[-\pi L/2,\pi L/2]`$ exist,
> are the Wiener integrals of the differentiated kernels, and these kernels have $`H`$-norm squared at most
> $`C_T(1+L)e^{-L^2/C_T}`$, uniformly in $`K\ge L`$ (Lemma S6.8).
>
> **(S-Z) Linear object** [(eq-linear-L); the variance, supremum and tail bounds of the linear part in the proof of
> Lemma 3.3 (L605–624) and the local supremum bound in the proof of Lemma 3.14 (L1172–1183)]. $`z_M`$ is a random element of $`\mathcal Z_M`$, a centred Gaussian field, and for
> all $`M\ge1`$, $`s,t\ge0`$, $`x,y\in\mathbb R`$:
> $`\mathbb E|z_M(t,x)|^2\le16`$, $`\mathbb E|z_M(t,x)-z_M(s,y)|^2\le16(|t-s|^{1/2}+|x-y|)`$; for every unit box
> $`Q=[t_0,t_0+1]\times[x_0,x_0+1]`$, $`q\ge1`$ and $`\lambda\ge1`$:
> $`\|\sup_Q|z_M|\|_{L^q(\mathbb P)}\le4C_0\sqrt q`$ and $`\mathbb P(\sup_Q|z_M|\ge4eC_0\sqrt\lambda)\le e^{-\lambda}`$, with a
> universal $`C_0`$ (Theorem S3.6). It solves the linear equation weakly (Lemma S3.8) and has the Ornstein–Uhlenbeck
> Fourier modes of Proposition S3.9.
>
> **(S-W) Well-posedness, Markov property** [L518–535, L747, L1067–1071]. For
> every $`\varphi\in C_{{\rm per},M}`$ and every $`\omega`$, $`\psi=\Psi_M(\varphi,z_M(\omega))`$ is the unique mild solution of
> (eq-psiL) with $`\beta=0`$, i.e. $`\psi-z_M`$ is the unique bounded uniformly continuous mild solution of
> $`\partial_tv=\partial_x^2v-v-F(v+z_M)`$, $`v(0)=\varphi`$; $`\Psi_M`$ is continuous; $`\psi`$ is adapted to the noise
> windows, satisfies the restart identity, and is a time-homogeneous Markov process with Feller kernels $`P^M_t`$
> satisfying Chapman–Kolmogorov (Theorem S4.5, Lemma S6.2, Proposition S6.3).
>
> **(S-P) Pointwise bound** [the conclusion of Lemma 3.2 (`measure:lem-pointwise`) at $`\beta=0`$, by a different route
> (Deviation 20, §B.1): in place of the differential inequality (eq-pointwise-p2), the maximum-principle step and
> [MW20a, Thm 4.2]; L538–583].
> There is $`C_p\ge1`$, depending only on $`p`$, such that for every $`M\gt 0`$, $`\varphi\in C_{{\rm per},M}`$ and $`z\in \mathcal Z_M`$:
> $`\|\Psi_M(\varphi,z)\|_{L^\infty([\frac12,1]\times[-1,1])}\le(C_p+1)(1+\|z\|_{L^\infty([0,1]\times[-2,2])})`$ (Corollary S5.3).
>
> **(S-St) Stationarity** [the space-time stationarity in the proof of Corollary 3.6 (`measure:cor-Ltx-bound`); L747]. Assume Theorem S9. If
> $`\Phi\sim\mu_M`$ is independent of $`W`$ and $`\psi=\Psi_M(\Phi,z_M)`$, then for all $`s\ge0`$, $`a\in\mathbb R`$ the field
> $`(t,x)\mapsto\psi(s+t,a+x)`$ has the same law on $`C([0,\infty)\times\mathbb R;\mathbb C)`$ as $`\psi`$
> (Proposition S6.4, Corollary S6.5).
>
> **(S-C) Synchronous coupling** [the coupled Langevin flows in the proof of Lemma 3.14 (`measure:lem-Wasserstein`); the
> inequality below by a different route (Deviation 20, §B.1), in place of the classical identity
> (eq-Wasser-6)–(eq-Wasser-7); L1067–1106].
> Let $`K\ge L\gt 0`$, $`\gamma`$ a coupling of $`\mu_K,\mu_L`$ on $`C(\mathbb R;\mathbb C)^2`$, $`(\Phi_K,\Phi_L)\sim\gamma`$ independent
> of $`W`$, $`\psi_M=\Psi_M(\Phi_M,z_M)`$, $`Z=z_K-z_L`$, $`r=\psi_K-\psi_L-Z`$. Assuming Theorem S9,
> $`\mathrm{Law}(\psi_K(t),\psi_L(t))`$ is a coupling of $`\mu_K,\mu_L`$ for every $`t\ge0`$; and for every $`\omega`$ and
> $`(t,x)\in[0,\infty)\times\mathbb R`$,
>
```math
|r(t,x)|^2\le\big[e^{t(\Delta-2)}|\Phi_K-\Phi_L|^2\big](x)+2\int_0^t\Big[e^{(t-s)(\Delta-2)}\big((|\psi_K|+|\psi_L|)^p|Z|\big)(s)\Big](x)\,\mathrm ds
```
> (Proposition S6.6, Lemma S6.7). This is the inequality the paper derives at L1100–1106, with $`C=2`$.
>
> **(S-Inv) Invariance** [L747, L981, L1072] is **Theorem S9** of Part II:
> $`\mu_MP^M_t=\mu_M`$ for all $`t\ge0`$, for the kernels $`P^M_t`$ of Proposition S6.3.

Every statement except (S-St), (S-C, marginals) and (S-Inv) is proved in §§1–6 without any input from §§7–9.
(S-P) holds surely, for every datum and every forcing path; (S-Z) holds uniformly in $`M\ge1`$ (the paper needs
$`M\ge10`$). No constant of (S-N)–(S-C) depends on $`M`$ except through the explicit condition $`M\ge1`$ in (S-Z) and
$`L\ge10`$ in (S-I).

*Relation to the paper's proofs.* Items (S-P) and the inequality in (S-C) are proved unconditionally, but they supply
the conclusions that the paper's proofs consume, not the intermediate classical inequalities of those proofs (the
differential inequality (eq-pointwise-p2) and the maximum-principle step in the proof of Lemma 3.2, and the
differential inequality (eq-Wasser-7) in the proof of Lemma 3.14). This is Deviation 20 of
[`docs/ERRATA-AND-DEVIATIONS.md`](../ERRATA-AND-DEVIATIONS.md) (§B.1). All other items supply the statements in the
form in which the paper uses them.

### 0.2 Strategy

1. **Noise** (§1). Two independent real isonormal processes on $`H`$ give a complex noise
   $`\zeta(h)=W_1(h)+iW_2(h)`$ (and its $`\mathbb C`$-linear extension). The periodic noise of volume $`M`$ is
   $`\zeta_M(h)=\zeta(h\mathbf 1_{[-\pi M,\pi M)})`$ for $`2\pi M`$-periodic $`h`$; so all volumes are driven by one noise and
   agree on common fundamental domains *by construction*. Disjoint time windows give independent
   $`\sigma`$-algebras (zero covariance of jointly Gaussian families). The only stochastic integration used is the
   Wiener integral of deterministic $`L^2`$ integrands, together with a Fubini lemma for it (Lemma S1.5), proved by an
   $`L^2(\Omega)`$ computation.
2. **Heat semigroup** (§2), on bounded uniformly continuous functions on $`\mathbb R`$; periodic functions form an
   invariant closed subspace. Besides kernel facts, two lemmas carry all the parabolic analysis: classical regularity
   of mild solutions whose data are smooth in $`x`$ (Lemma S2.5), and the **Kato–Duhamel inequality** (Lemma S2.7): if
   $`r`$ is the mild solution of $`(\partial_t+a-\partial_x^2)r=G`$ with bounded continuous $`G`$, then
   $`|r|^2\le e^{t(\Delta-2a)}|r_0|^2+\int_0^te^{(t-s)(\Delta-2a)}2\mathrm{Re}(\bar rG)\,\mathrm ds`$. It is
   proved by mollifying $`r`$ in $`x`$ only (which commutes with the semigroup), applying the classical computation
   $`(\partial_t-\partial_x^2)|r_\varepsilon|^2=2\mathrm{Re}(\bar r_\varepsilon(\partial_t-\partial_x^2)r_\varepsilon)-2|\partial_xr_\varepsilon|^2`$
   and the weak maximum principle for bounded classical subsolutions, and letting $`\varepsilon\to0`$. No Schauder theory.
3. **Linear object** (§3): $`z_M(t,x)=\sqrt2\zeta(k^M_{t,x})`$. Parseval for the periodized heat kernel replaces the
   paper's Itô isometry and gives the variance and increment bounds of L605–611 uniformly in $`M\ge1`$ and for all
   times. A Gaussian chaining lemma on parabolic dyadic grids (the grids of L614–618) gives a continuous version,
   supremum moments $`C\sqrt q`$ and Gaussian tails on every unit box. The version is a fixed Borel function of countably
   many Wiener integrals, so the same construction applied to any isonormal pair (e.g. the shifted noise) has the same
   law; this is what makes the restart argument clean. Also: the weak linear equation, the restart identity
   $`z(s+\cdot)-e^{\cdot(\Delta-1)}z(s)=z[\theta_sW]`$, and the Fourier modes as Ornstein–Uhlenbeck processes defined by
   integration by parts against continuous Brownian paths.
4. **Random PDE** (§4): $`\partial_tv=\partial_x^2v-v-F(v+z)`$ for every continuous forcing $`z`$, by Picard iteration in
   $`C([0,\tau];X)`$, the a priori bound $`\|v(t)\|_\infty^2\le\|\varphi\|_\infty^2+2^p\sup_{s\le t}\|z(s)\|_\infty^{p+1}`$ from the
   Kato–Duhamel inequality and the pointwise dissipativity $`-2\mathrm{Re}(\bar vF(v+z))\le-2^{-p}|v|^{p+1}+2^{p+1}|z|^{p+1}`$,
   global existence, uniqueness (Gronwall), local Lipschitz dependence on $`(\varphi,z)`$, causality, translation
   equivariance, the cocycle identity, stability under perturbations (an optional tool), the weak formulation.
5. **Barrier** (§5): for the mollified remainder $`\chi_\varepsilon=|v_\varepsilon|^2`$ the classical inequality
   $`(\partial_t-\partial_x^2)\chi_\varepsilon\le-2^{-p}\chi_\varepsilon^{(p+1)/2}+2^{p+1}\|z\|^{p+1}_{L^\infty(Q)}+\eta_\varepsilon`$ holds on
   $`Q=[0,1]\times[-2,2]`$ with $`\eta_\varepsilon\to0`$; the explicit supersolution
   $`B=B_1\big(t^{-2/(p-1)}+(4-x^2)^{-4/(p-1)}\big)+B_0`$, which blows up on the parabolic boundary of $`Q`$, and a
   first-touch argument bound $`\chi_\varepsilon`$ on $`[\frac12,1]\times[-1,1]`$ independently of the datum and of $`M`$.
   This replaces [MW20a, Thm 4.2] for $`\beta=0`$, for every real $`p\gt 1`$.
6. **Solution map and its probabilistic properties** (§6): $`\psi=\Psi_M(\Phi,z_M[W])`$. Adaptedness, the stochastic
   restart identity $`\psi(s+\cdot)=\Psi_M(\psi(s),z_M[\theta_sW])`$, the Markov property (by the generic
   `conditional_markov_from_restart`), Chapman–Kolmogorov. **Stationarity of path windows** follows directly: by the
   restart identity, $`\psi(s+\cdot)`$ is the image under the fixed map $`\Psi_M`$ of a pair (state at time $`s`$, restarted
   linear object) that is independent and has law $`\mu_M\otimes\mathfrak z_M`$ by Theorem S9, which is the law of
   $`(\Phi,z_M)`$; spatial stationarity uses translation equivariance, the translation invariance of $`\mu_M`$
   (`map_translate_gibbs`) and of the Gaussian law $`\mathfrak z_M`$. Finally the synchronous coupling and the pathwise
   Duhamel inequality for $`r=\psi_K-\psi_L-Z`$ (Kato–Duhamel plus the monotonicity of $`F`$).

### 0.3 List of results

Part I (§§1–6):

| No. | Content |
|---|---|
| Def. S1.1, Lemma S1.2 | isonormal pair, complex noise $`\zeta`$; linearity, isometry, $`\mathbb E[\zeta(h)\zeta(g)]=0`$ |
| Def. S1.3, Lemma S1.4 | window $`\sigma`$-algebras (with null sets), time shift $`\theta_s`$; independence of past and future windows; the shifted noise is isonormal and future-measurable |
| Lemma S1.5 | Wiener–Fubini for deterministic integrands |
| Def. S1.6, Lemma S1.7 | periodic noises $`\zeta_M`$ from the common noise; agreement on fundamental domains; translation invariance |
| Lemma S2.1 | free massive heat kernel: positivity, mass, semigroup, heat equation, $`L^1`$ norms of derivatives, Fourier multiplier |
| Lemma S2.2 | periodized kernel $`H^M`$: Fourier series, positivity, symmetry, mass, Chapman–Kolmogorov |
| Lemma S2.3 | the semigroups $`S_b(t)`$ on $`X=BUC(\mathbb R;\mathbb C)`$; periodic functions; Fourier multiplier $`e^{-t\langle n\rangle^2}`$ |
| Lemma S2.4 | Duhamel operator on $`C([0,T];X)`$; commutation with spatial mollification |
| Lemma S2.5 | classical regularity when data and forcing are $`C^2`$ in $`x`$ |
| Lemma S2.6 | weak maximum principle for bounded classical subsolutions on $`[0,T]\times\mathbb R`$ |
| Lemma S2.7 | Kato–Duhamel inequality for $`\vert r\vert ^2`$ (regularization by spatial mollification) |
| Lemma S2.8 | kernel identity against test functions (Duhamel for the adjoint) |
| Def. S3.1, Lemma S3.2 | kernels $`k^M_{t,x}\in H`$; variance, increment and covariance formulas, uniform in $`M\ge1`$ |
| Lemma S3.3 | Gaussian maximal inequality from even moments |
| Lemma S3.4 | Gaussian chaining on parabolic dyadic grids: sup moments, tails, uniform continuity |
| Def. S3.5, Thm. S3.6 | the extension map; the continuous linear object $`z_M[W']`$ for every isonormal pair $`W'`$; its law $`\mathfrak z_M`$; bounds uniform in $`M\ge1`$ |
| Lemma S3.7 | spatial invariance of $`\mathfrak z_M`$, adaptedness, restart identity of the linear object |
| Lemma S3.8 | weak form of the linear equation |
| Prop. S3.9 | Fourier modes: independent complex Brownian motions, OU modes by integration by parts, stationary variance $`2/\langle n\rangle^2`$ |
| Lemma S3.10 | differentiable versions of Wiener-integral fields with smooth kernels |
| Lemma S4.1 | the nonlinearity: $`C^1`$ bounds, Lipschitz, growth, monotonicity, dissipativity |
| Def. S4.2, Prop. S4.3 | mild solutions; local existence and uniqueness (Picard) |
| Lemma S4.4 | a priori bound from the Kato–Duhamel inequality |
| Thm. S4.5 | global well-posedness; the continuous solution maps $`v[\cdot,\cdot]`$, $`\Psi_M`$; causality, equivariance, periodicity, cocycle |
| Lemma S4.6 | stability under perturbations (optional tool; not used by Part II) |
| Lemma S4.7 | weak formulation |
| Lemma S5.1 | local barrier lemma (classical) |
| Prop. S5.2 | interior bound for the mild remainder, independent of datum and volume |
| Cor. S5.3 | Lemma 3.2 (`measure:lem-pointwise`) for $`\beta=0`$ |
| Def. S6.1, Lemma S6.2 | the stochastic setting and solution map; measurability, adaptedness, restart, equivariance |
| Prop. S6.3 | Markov property, kernels $`P^M_t`$, Feller property, Chapman–Kolmogorov, law of $`\psi(t)`$; (e) $`P^M_t`$ is the kernel of Part II's Theorem S9 |
| Prop. S6.4, Cor. S6.5 | stationarity of path windows (given S9); unit-window laws; unit-window tail (no S9 needed); realization independence |
| Prop. S6.6 | synchronous coupling: construction, marginals, the field $`Z`$ |
| Lemma S6.7 | Duhamel inequality for $`r=\psi_K-\psi_L-Z`$ |
| Lemma S6.8 | differentiability of $`Z`$ on the interior rectangle; $`K`$-uniform Gaussian bound of the kernels (inputs to L1162–1171) |

Part II (§§7–9):

| No. | Content |
|---|---|
| Lemmas S7.1–S7.3 | Gronwall for piecewise $`C^1`$ curves; the finite-dimensional Gibbs law $`e^{-U}`$; the auxiliary Hamiltonian flow |
| Prop. S7.4, Lemma S7.5 | exact invariance of the Gaussian-momentum-refresh kernel; one-step expansion using only the local Lipschitz bound of $`\nabla U`$ |
| Lemmas S7.6, S7.7, Prop. S7.8, Thm. S7.9 | pathwise Langevin equation; refresh chain driven by Brownian increments; its convergence; finite-dimensional Langevin invariance |
| Lemmas S8.1–S8.5, Thm. S8.6, Cor. S8.7 | nonlinearity and Galerkin potential; Galerkin Gibbs law; Brownian and OU modes; the Galerkin equation; Galerkin invariance; the weighted identity on the common Gaussian field |
| Lemmas S9.1–S9.4, Prop. S9.5 | law of the linear part; Fourier coefficients of the continuum solution; comparison through monotonicity; high-mode error; convergence of the Galerkin coefficients |
| **Thm. S9**, Cor. S9.6 | $`\mu_LP^L_t=\mu_L`$ for all $`t\ge0`$; the form used by the paper |

### 0.4 Logical order; the interface with Part II

§1 → §2 → §3 (uses §1, §2) → §4 (uses §2 only) → §5 (uses §2, §4) → §6 (uses everything, and Theorem S9 for
Proposition S6.4, Corollary S6.5(a) and the marginal statement of Proposition S6.6(a)). Part II uses from Part I
exactly its requirements [R1]–[R5] (Part II §II.D): the noise [R1] (Definitions S1.1, S1.3), the Brownian modes and
the OU realization of $`z_L`$ [R2], [R3] (Proposition S3.9, Theorem S3.6), the heat semigroup [R4] (Lemma S2.3(a), (b))
and the mild solution map [R5] (Theorem S4.5(f), Lemma S6.2(a), (e)). It does not use continuous dependence,
Lemma S4.6, the barrier, the Markov property or Proposition S6.3(a)–(d), restart, stationarity, the coupling, or the
supremum bounds. Part I uses from Part II only Theorem S9; Proposition S6.3(e) shows that its kernel is $`P^M_t`$. The
interface is stated once, in §II.D; §D summarizes it.

---

## 1. Conventions, standard facts, and the noise

### 1.1 Notation

- $`p\gt 1`$ real; $`F(z):=|z|^{p-1}z`$ for $`z\in\mathbb C`$ ($`F(0)=0`$). Complex numbers are never ordered; scalar
  comparisons are made for $`|v|^2`$ and other real quantities.
- $`X:=BUC(\mathbb R;\mathbb C)`$, the bounded uniformly continuous functions with the sup norm $`\|\cdot\|`$ (a Banach
  space). For $`T\gt 0`$, $`C([0,T];X)`$ carries $`\|f\|_{T}:=\sup_{t\le T}\|f(t)\|`$. A function
  $`f:[0,T]\times\mathbb R\to\mathbb C`$ and the map $`t\mapsto f(t,\cdot)`$ are identified; $`f\in C([0,T];X)`$ iff $`f`$ is
  bounded and uniformly continuous on $`[0,T]\times\mathbb R`$.
- $`M\gt 0`$ denotes a volume; $`C_{{\rm per},M}\subseteq X`$ is the closed subspace of $`2\pi M`$-periodic functions (as a
  subset of $`C(\mathbb R;\mathbb C)`$ it is closed, and the compact-open and sup-norm topologies agree on it).
  $`\mathcal Z_M`$ is the set of continuous $`z:[0,\infty)\times\mathbb R\to\mathbb C`$ with $`z(t,x+2\pi M)=z(t,x)`$ and $`z(0,\cdot)=0`$,
  with the compact-open topology; it is a closed subset of the Polish space $`C([0,\infty)\times\mathbb R;\mathbb C)`$, and
  on $`\mathcal Z_M`$ this topology is that of uniform convergence on $`[0,T]\times\mathbb R`$ for every $`T`$. Every $`z\in \mathcal Z_M`$
  defines $`t\mapsto z(t)\in C([0,\infty);C_{{\rm per},M})`$ (uniform continuity on $`[0,T]\times[0,2\pi M]`$ and
  periodicity). $`\mathcal P_M\supseteq \mathcal Z_M`$ is the closed set of continuous $`2\pi M`$-periodic-in-$`x`$ fields on
  $`[0,\infty)\times\mathbb R`$ (no condition at $`t=0`$), with the same topology; it carries the solutions.
- Translations: $`(\tau_af)(x):=f(x+a)`$; for fields $`(\tau_az)(t,x):=z(t,x+a)`$; time shifts of fields
  $`(z(s+\cdot))(t,x):=z(s+t,x)`$.
- $`\mathbb Z_M:=M^{-1}\mathbb Z`$, $`\langle n\rangle:=(1+n^2)^{1/2}`$, $`\lambda_n:=\langle n\rangle^2`$,
  $`e_n(x):=(2\pi M)^{-1/2}e^{inx}`$ ($`n\in\mathbb Z_M`$), $`\widehat f(n):=\int_{-\pi M}^{\pi M}f\,\overline{e_n}`$.
- $`\mathbb D`$: the dyadic rationals; $`D:=(\mathbb D\cap[0,\infty))\times\mathbb D`$, a countable dense subset of
  $`[0,\infty)\times\mathbb R`$.
- $`H:=L^2((0,\infty)\times\mathbb R;\mathbb R)`$ (Lebesgue measure), $`\langle h,g\rangle=\iint hg`$; $`H_{\mathbb C}`$ its
  complexification $`L^2((0,\infty)\times\mathbb R;\mathbb C)`$, $`\langle h,g\rangle=\iint h\bar g`$.
- Heat kernels: $`g_t(x):=(4\pi t)^{-1/2}e^{-x^2/(4t)}`$ ($`t\gt 0`$), $`q_t:=e^{-t}g_t`$ (the paper's $`q_r`$, L1153).
  For $`b\in\mathbb R`$: $`S_b(t)f:=e^{-bt}g_t*f`$ ($`t\gt 0`$), $`S_b(0)f:=f`$; $`S:=S_1=e^{t(\Delta-1)}`$; $`S_2=e^{t(\Delta-2)}`$.
  Periodized kernel $`H^M_t(x,y):=\sum_{m\in\mathbb Z}q_t(x-y+2\pi mM)`$.
- Mollifier: $`\rho\in C_c^\infty(\mathbb R)`$, $`\rho\ge0`$, $`\mathrm{supp}\rho\subseteq[-1,1]`$, $`\int\rho=1`$,
  $`\rho_\varepsilon(x):=\varepsilon^{-1}\rho(x/\varepsilon)`$. On fields, $`\rho_\varepsilon*`$ acts in $`x`$ only.
- Probability: $`(\Omega,\mathcal F,\mathbb P)`$; $`\mathcal N`$ the $`\mathbb P`$-null sets of $`\mathcal F`$; $`\perp`$ independence;
  $`\|Y\|_q:=(\mathbb E|Y|^q)^{1/q}`$. A *complex Gaussian family* is a family of complex random variables whose real and
  imaginary parts form a centred jointly Gaussian family.

### 1.2 Standard facts used

Each is a black box with a reference; where the reference is more general, the specialization is stated.
Numbering: Part I's facts are SF1–SF12 (below), Part II's are SF-A–SF-G (§II.0), and the facts of the periodic-flow note
[`docs/notes/periodic-flow-strichartz.md`](periodic-flow-strichartz.md) (PF) are always cited with the prefix, as PF SF1–PF SF13.
Bibliographic locations that were not independently checked are marked "(location not checked)".

- **SF1 (Fourier series on $`\mathbb T_M`$).** $`\{e_n\}_{n\in\mathbb Z_M}`$ is an orthonormal basis of
  $`L^2(-\pi M,\pi M)`$; Parseval; two continuous periodic functions with equal Fourier coefficients are equal; if
  $`\sum_n|c_n|\lt \infty`$ then $`\sum_nc_ne_n`$ converges uniformly to a continuous periodic function with coefficients
  $`c_n`$. Reference and reduction to $`2\pi`$-periodic functions: PF SF1
  (Katznelson, *An Introduction to Harmonic Analysis*, Ch. I).
- **SF2 (Gaussian families).** (a) The law of a centred Gaussian vector in $`\mathbb R^n`$ is determined by its
  covariance matrix; linear images of Gaussian vectors are Gaussian. (b) If $`(Y_i)_{i\in I}`$ is a centred Gaussian
  family, $`I=I_1\sqcup I_2`$ and $`\mathrm{Cov}(Y_i,Y_j)=0`$ for $`i\in I_1`$, $`j\in I_2`$, then
  $`\sigma(Y_i:i\in I_1)\perp\sigma(Y_j:j\in I_2)`$; hence, by induction and the $`\pi`$–$`\lambda`$ theorem, if
  $`I=\bigsqcup_{j\in J}I_j`$ with $`J`$ countable and vanishing covariances between different blocks, the
  $`\sigma`$-algebras $`\sigma(Y_i:i\in I_j)`$, $`j\in J`$, are mutually independent (it suffices to check finitely many
  blocks, and each finite family follows from the two-block case applied to $`I_{j_1}`$ and $`\bigcup_{k\ge2}I_{j_k}`$). (c) For $`\gamma\sim N(0,1)`$ and $`k\in\mathbb N`$:
  $`\mathbb E\gamma^{2k}=(2k-1)!!\le(2k-1)^k`$. References: Bogachev, *Gaussian Measures*, §1.2 (location not checked);
  Mathlib `ProbabilityTheory.IsGaussianProcess.indepFun_of_covariance_eq_zero` for (b);
  `InfiniteVolume.integral_pow_even_gaussianReal_le` for (c).
  (d) A random vector $`Y`$ in $`\mathbb R^m`$ is centred Gaussian with covariance $`C`$ iff
  $`\mathbb Ee^{i\langle y,Y\rangle}=e^{-\langle y,Cy\rangle/2}`$ for all $`y`$, and the characteristic function determines the law (Lévy
  uniqueness; Mathlib `Measure.ext_of_charFun`); a vector with independent centred Gaussian blocks is centred Gaussian;
  a family of real processes is *jointly centred Gaussian* if all finite subfamilies of their values are (Kallenberg,
  *Foundations of Modern Probability*, 2nd ed., Ch. 13, not checked).
- **SF3 (isonormal processes, product spaces).** For every separable real Hilbert space $`\mathcal H`$ there are a
  probability space and a family $`(\mathbf W(h))_{h\in\mathcal H}`$ such that every finite subfamily is a centred Gaussian
  vector with covariance $`\langle h_i,h_j\rangle`$. (Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed.,
  §1.1.1; in Lean `InfiniteVolume.exists_isonormal_infinitePi`, built from i.i.d. $`N(0,1)`$ coordinates over a
  countable Hilbert basis with `Measure.infinitePi`.) Product probability spaces carry independent random elements
  with prescribed laws.
- **SF4 (independence bookkeeping).** (a) If $`\mathcal A\perp(\mathcal B\vee\mathcal C)`$ and $`\mathcal B\perp\mathcal C`$, then
  $`(\mathcal A\vee\mathcal B)\perp\mathcal C`$ (the sets $`A\cap B`$ form a $`\pi`$-system generating $`\mathcal A\vee\mathcal B`$, and
  $`\mathbb P(A\cap B\cap C)=\mathbb P(A)\mathbb P(B)\mathbb P(C)=\mathbb P(A\cap B)\mathbb P(C)`$; Dynkin). (b) If $`\mathcal A\perp\mathcal B`$
  then $`(\mathcal A\vee\mathcal N)\perp(\mathcal B\vee\mathcal N)`$ (`InfiniteVolume.indep_nullSigma_sup`). (c) If $`\xi`$ is
  $`\mathcal A`$-measurable, $`\eta\perp\mathcal A`$, and $`\Phi`$ is bounded and jointly measurable, then
  $`\mathbb E[\Phi(\xi,\eta)\mid\mathcal A]=\int\Phi(\xi,y)\,\mathbb P_\eta(\mathrm dy)`$ a.s. (Kallenberg, *Foundations of Modern
  Probability*, 2nd ed., Thm. 6.4, location not checked). (d) If
  $`\xi\perp\eta`$ then $`\mathrm{Law}(\xi,\eta)=\mathrm{Law}(\xi)\otimes\mathrm{Law}(\eta)`$.
- **SF5 (laws on path spaces).** For $`T=[0,\infty)\times\mathbb R`$ or $`T=\mathbb R`$, $`C(T;\mathbb C)`$ with the compact-open
  topology is Polish; its Borel $`\sigma`$-algebra is generated by the evaluations at the points of a countable dense
  $`D_T\subseteq T`$; two Borel probability measures with the same finite-dimensional distributions on $`D_T`$ coincide;
  Borel sets of a product of Polish spaces form the product $`\sigma`$-algebra. (Proof as PF SF9, plus the $`\pi`$–$`\lambda`$ theorem, Billingsley, *Probability and Measure*,
  Thm. 3.3.)
- **SF6 (integration).** Fubini–Tonelli; Fatou; dominated convergence; differentiation under the integral sign with an
  integrable dominating function for the derivative; Minkowski's integral inequality (Folland, *Real Analysis*,
  2nd ed., Thms. 2.37, 2.18, 2.24, 2.27, 6.19). A function on $`E\times\Omega`$ that is continuous in $`e`$ ($`E`$ separable metric)
  and measurable in $`\omega`$ is jointly measurable (Carathéodory; Aliprantis–Border, *Infinite Dimensional Analysis*,
  3rd ed., Lemma 4.51, not checked).
- **SF7 (Bochner integrals in a Hilbert space).** For a compact metric space $`E`$ with a finite Borel measure $`m`$ and a
  continuous $`e\mapsto h_e\in\mathcal H`$, the Bochner integral $`\int h_e\,m(\mathrm de)`$ exists,
  $`\|\int h\|\le\int\|h\|`$, and $`\langle\int h_e\,m(\mathrm de),g\rangle=\int\langle h_e,g\rangle\,m(\mathrm de)`$. If
  $`\kappa:[t_1,t_2]\to\mathcal H`$ is $`C^1`$, then $`\kappa(t)-\kappa(t_1)=\int_{t_1}^t\kappa'(s)\,\mathrm ds`$. (Hytönen–van
  Neerven–Veraar–Weis, *Analysis in Banach Spaces I*, §1.2, location of the individual statements not checked.)
  Continuous $`X`$-valued functions on compact intervals are Riemann integrable, and bounded linear operators and point
  evaluations commute with the integral.
- **SF8 (Gaussian integrals).** $`\int g_t=1`$, $`g_t*g_s=g_{t+s}`$, $`\int g_t(w)e^{-i\xi w}\mathrm dw=e^{-t\xi^2}`$,
  $`\int w^2g_t(w)\mathrm dw=2t`$, $`\partial_tg_t=\partial_x^2g_t`$. (Mathlib `integral_gaussian`,
  `fourierIntegral_gaussian`; the last two by direct computation.)
- **SF9 (Gronwall).** If $`e:[0,T]\to[0,\infty)`$ is bounded and measurable and $`e(t)\le a+b\int_0^te`$ for all $`t`$
  ($`a,b\ge0`$), then $`e(t)\le ae^{bt}`$. (Iterate the inequality $`k`$ times: $`e(t)\le a\sum_{j\lt k}(bt)^j/j!+\sup e\,(bt)^k/k!`$.)
- **SF10 (Banach fixed point theorem).** A contraction of a nonempty closed subset of a Banach space into itself
  has a unique fixed point. (Kreyszig, *Introductory Functional Analysis with Applications*, Thm. 5.1-2, stated for
  complete metric spaces, of which a closed subset of a Banach space is one; location not checked. Mathlib
  `ContractingWith.fixedPoint`, `ContractingWith.fixedPoint_isFixedPt`.)
- **SF11 (extension).** A function uniformly continuous on a dense subset of a compact metric space, with values in
  $`\mathbb C`$, has a unique continuous extension, with the same supremum of its modulus. (Rudin, *Principles of
  Mathematical Analysis*, 3rd ed., Ch. 4, Exercise 13, for a dense subset of a metric space and values in
  $`\mathbb R^k`$; the supremum statement follows from density and continuity. Mathlib `UniformContinuous` extension,
  `IsDenseInducing.extend`.)
- **SF12 (elementary calculus).** (a) Mean value inequality: if $`G:\mathbb R^2\to\mathbb R^2`$ is $`C^1`$ on a
  neighbourhood of the segment $`[a,b]`$, then $`|G(a)-G(b)|\le\sup_{[a,b]}\|DG\|\,|a-b|`$ (Rudin, *Principles*, Thm. 9.19;
  Mathlib `Convex.norm_image_sub_le_of_norm_fderiv_le`). (b) Young's inequality $`xy\le x^r/r+y^{r'}/r'`$ for $`x,y\ge0`$,
  $`\frac1r+\frac1{r'}=1`$ (Folland, *Real Analysis*, 2nd ed., Lemma 6.1; Mathlib `Real.young_inequality`). (c) Linear
  change of variables in $`\mathbb R^2`$ (Folland, Thm. 2.44), used with Fubini for the triangle in Lemma S2.5.

Not used anywhere: Itô integrals with random integrands, Itô's formula, martingales, Girsanov, Schauder estimates,
general Kolmogorov–Chentsov theorems in several parameters, strong Markov property, Fernique's theorem.

### 1.3 The noise

**Definition S1.1 (isonormal pair; complex noise).** An *isonormal pair* on $`(\Omega,\mathcal F,\mathbb P)`$ is a family
$`W=(W_1(h),W_2(h))_{h\in H}`$ of real random variables such that for all $`n`$, $`h_1,\dots,h_n\in H`$ and
$`j_1,\dots,j_n\in\{1,2\}`$ the vector $`(W_{j_1}(h_1),\dots,W_{j_n}(h_n))`$ is centred Gaussian with
$`\mathbb E[W_j(h)W_{j'}(g)]=\delta_{jj'}\langle h,g\rangle`$. Equivalently, $`\mathbf W(h,g):=W_1(h)+W_2(g)`$ is an isonormal process on
$`H\oplus H`$ (and conversely $`W_1(h)=\mathbf W(h,0)`$, $`W_2(h)=\mathbf W(0,h)`$); so isonormal pairs exist (SF3; $`H\oplus H`$ is
separable). The *complex noise* of $`W`$ is
```math
\zeta(h):=W_1(\mathrm{Re}h)-W_2(\mathrm{Im}h)+i\big(W_2(\mathrm{Re}h)+W_1(\mathrm{Im}h)\big)\qquad(h\in H_{\mathbb C}),
```
the formal $`\iint h\,(\xi_1+i\xi_2)`$ for independent real white noises $`\xi_1,\xi_2`$. For real $`h`$,
$`\zeta(h)=W_1(h)+iW_2(h)`$; all kernels used for the dynamics are real.

**Lemma S1.2 (basic properties).** Let $`W`$ be an isonormal pair.

(a) For $`a,b\in\mathbb R`$, $`h,g\in H`$: $`W_j(ah+bg)=aW_j(h)+bW_j(g)`$ a.s.; for $`\alpha,\beta\in\mathbb C`$,
$`h,g\in H_{\mathbb C}`$: $`\zeta(\alpha h+\beta g)=\alpha\zeta(h)+\beta\zeta(g)`$ a.s.

(b) $`\mathbb E[\zeta(h)\overline{\zeta(g)}]=2\langle h,g\rangle`$ and $`\mathbb E[\zeta(h)\zeta(g)]=0`$ for $`h,g\in H_{\mathbb C}`$; in
particular $`\mathbb E|\zeta(h)|^2=2\|h\|^2`$ ("Wiener isometry").

(c) If $`h^{(k)}\to h`$ in $`H_{\mathbb C}`$, then $`\zeta(h^{(k)})\to\zeta(h)`$ in $`L^2(\mathbb P)`$.

(d) For real $`h_1,\dots,h_n`$, the vectors $`(\mathrm{Re}\zeta(h_i))_i=(W_1(h_i))_i`$ and
$`(\mathrm{Im}\zeta(h_i))_i=(W_2(h_i))_i`$ are independent centred Gaussian vectors with covariance
$`\langle h_i,h_j\rangle`$ each: the real and imaginary parts of $`\zeta`$ are independent real white noises of unit
intensity (L521–526). $`\{\zeta(h):h\in H_{\mathbb C}\}`$ is a complex Gaussian family.

*Proof.* (a) Expanding with the covariances, $`\mathbb E|W_j(ah+bg)-aW_j(h)-bW_j(g)|^2=\|ah+bg-ah-bg\|^2=0`$. Real
linearity of $`\zeta`$ follows; for $`\alpha=i`$: with $`h=h_1+ih_2`$, $`ih=-h_2+ih_1`$, and both $`\zeta(ih)`$ and $`i\zeta(h)`$
equal $`-W_1(h_2)-W_2(h_1)+i(W_1(h_1)-W_2(h_2))`$. (b) For real $`h,g`$:
$`\mathbb E[(W_1h+iW_2h)(W_1g-iW_2g)]=2\langle h,g\rangle`$ and $`\mathbb E[(W_1h+iW_2h)(W_1g+iW_2g)]=\langle h,g\rangle-\langle h,g\rangle=0`$;
the general case follows by (a), sesquilinearity and bilinearity. (c) By (a), (b):
$`\mathbb E|\zeta(h^{(k)})-\zeta(h)|^2=2\|h^{(k)}-h\|^2`$. (d) By definition, since $`\mathbb E[W_1(h)W_2(g)]=0`$ and SF2(b);
real and imaginary parts of $`\zeta(h)`$ are real linear combinations of the $`W_j`$. $`\square`$

**Definition S1.3 (noise windows, time shift).** For $`0\le a\lt b\le\infty`$ let
$`H_{(a,b)}:=\{h\in H:h=0\text{ a.e. outside }(a,b)\times\mathbb R\}`$ and
```math
\mathcal G_{(a,b)}:=\sigma\big(W_j(h):j\in\{1,2\},\ h\in H_{(a,b)}\big)\vee\mathcal N,\qquad\mathcal G_\infty:=\mathcal G_{(0,\infty)}.
```
For $`s\ge0`$ let $`(T_sh)(r,y):=h(r-s,y)\mathbf 1_{r\gt s}`$ and $`\theta_sW:=(W_1\circ T_s,W_2\circ T_s)`$.

**Lemma S1.4 (independence of windows; shifts).** Let $`W`$ be an isonormal pair and $`s\gt 0`$.

(a) $`\mathcal G_{(0,s)}\perp\mathcal G_{(s,\infty)}`$.

(b) $`T_s`$ is a linear isometry of $`H`$ onto $`H_{(s,\infty)}`$; $`\theta_sW`$ is an isonormal pair; every
$`(\theta_sW)_j(h)`$ is $`\mathcal G_{(s,\infty)}`$-measurable; the complex noise of $`\theta_sW`$ is $`h\mapsto\zeta(T_sh)`$.

(c) If $`\xi`$ is a random element of some measurable space with $`\sigma(\xi)\perp\sigma(W)`$, then
$`(\sigma(\xi)\vee\mathcal G_{(0,s)})\perp\mathcal G_{(s,\infty)}`$; and also, for $`s=0`$, $`(\sigma(\xi)\vee\mathcal N)\perp\mathcal G_\infty`$.

*Proof.* (a) $`\{W_j(h)\}`$ is a centred Gaussian family; for $`h\in H_{(0,s)}`$, $`g\in H_{(s,\infty)}`$:
$`\mathbb E[W_j(h)W_{j'}(g)]=\delta_{jj'}\langle h,g\rangle=0`$ (a.e. disjoint supports). SF2(b), then SF4(b). (b) Lebesgue measure
is translation invariant, so $`\|T_sh\|=\|h\|`$ and $`\langle T_sh,T_sg\rangle=\langle h,g\rangle`$; hence the covariances of
$`\theta_sW`$ are those of an isonormal pair, and $`T_sh\in H_{(s,\infty)}`$; surjectivity onto $`H_{(s,\infty)}`$ is clear
($`h=T_s(h(\cdot+s,\cdot))`$). The last claim is the definition of $`\zeta`$ applied to $`T_s`$, which is real. (c)
$`\sigma(\xi)\perp\sigma(W)`$ gives $`\sigma(\xi)\perp\mathcal G_\infty\supseteq\mathcal G_{(0,s)}\vee\mathcal G_{(s,\infty)}`$ (SF4(b));
with (a) and SF4(a) the claim follows. The case $`s=0`$ is SF4(b). $`\square`$

**Lemma S1.5 (Wiener–Fubini).** Let $`W`$ be an isonormal pair, $`E`$ a compact metric space with a finite Borel measure
$`m`$, $`e\mapsto h_e\in H_{\mathbb C}`$ continuous, and $`Y:E\times\Omega\to\mathbb C`$ jointly measurable with $`Y(e,\cdot)=\zeta(h_e)`$
a.s. for every $`e\in E`$. Let $`a:E\to\mathbb C`$ be bounded Borel. Then $`\int_E|Y(e,\omega)|\,m(\mathrm de)\lt \infty`$ for a.e.
$`\omega`$, and
```math
\int_Ea(e)Y(e,\cdot)\,m(\mathrm de)=\zeta\Big(\int_Ea(e)h_e\,m(\mathrm de)\Big)\quad\text{a.s.},
```
where the integral on the right is the Bochner integral in $`H_{\mathbb C}`$. If $`(e,r,y)\mapsto h_e(r,y)`$ is jointly
measurable, this Bochner integral is the class of $`(r,y)\mapsto\int_Ea(e)h_e(r,y)\,m(\mathrm de)`$.

*Proof.* $`c:=\sup_e\|h_e\|\lt \infty`$ by compactness. By Tonelli,
$`\mathbb E\int|Y|\,\mathrm dm=\int\mathbb E|Y(e)|\,\mathrm dm\le\sqrt2\,c\,m(E)`$, which gives the first claim; put
$`U:=\int aY\,\mathrm dm`$ (defined a.s.) and $`\bar h:=\int ah\,\mathrm dm`$ (SF7). Since
$`\mathbb E\iint|a(e)a(e')Y(e)Y(e')|\le\|a\|_\infty^2(\sqrt2cm(E))^2\lt \infty`$, Fubini and Lemma S1.2(b) give
$`\mathbb E|U|^2=\iint a(e)\overline{a(e')}\,2\langle h_e,h_{e'}\rangle=2\|\bar h\|^2`$ (SF7 twice) and
$`\mathbb E[U\overline{\zeta(\bar h)}]=\int a(e)\,2\langle h_e,\bar h\rangle=2\|\bar h\|^2`$. Hence
$`\mathbb E|U-\zeta(\bar h)|^2=2\|\bar h\|^2-4\|\bar h\|^2+2\|\bar h\|^2=0`$. For the last claim, the pointwise integral
$`\tilde h`$ lies in $`H_{\mathbb C}`$ by Minkowski's integral inequality ($`\|\tilde h\|\le\|a\|_\infty\int\|h_e\|\,\mathrm dm`$), and for
$`g\in H_{\mathbb C}`$ Fubini gives $`\langle\tilde h,g\rangle=\int a(e)\langle h_e,g\rangle\,\mathrm dm=\langle\bar h,g\rangle`$. $`\square`$

*Remark.* In all uses $`Y(e,\omega)`$ is continuous in $`e`$ for each $`\omega`$ and measurable in $`\omega`$, hence jointly
measurable (SF6).

**Definition S1.6 (periodic noises from the common noise).** For $`M\gt 0`$ let $`\mathsf H^M`$ be the real Hilbert space of
measurable $`h:(0,\infty)\times\mathbb R\to\mathbb R`$, $`2\pi M`$-periodic in $`y`$, with
$`\|h\|_{\mathsf H^M}^2:=\int_0^\infty\!\int_{-\pi M}^{\pi M}h^2\lt \infty`$ (that is, $`L^2((0,\infty)\times\mathbb T_M)`$), and $`\mathsf H^M_{\mathbb C}`$
its complexification. Let $`J_M:\mathsf H^M\to H`$, $`J_Mh:=h\,\mathbf 1_{[-\pi M,\pi M)}(y)`$, a linear isometry, and for
$`h\in H`$ vanishing outside $`(0,\infty)\times[-\pi M,\pi M]`$ let $`P_Mh(r,y):=\sum_{m\in\mathbb Z}h(r,y+2\pi mM)`$ (its periodization;
$`P_Mh\in \mathsf H^M`$). Define $`W^M_j:=W_j\circ J_M`$ and
```math
\zeta_M(h):=\zeta(J_Mh)\qquad(h\in \mathsf H^M_{\mathbb C}).
```

**Lemma S1.7 (the periodic noises).** Let $`W`$ be an isonormal pair and $`M\gt 0`$.

(a) $`(W^M_1,W^M_2)`$ is an isonormal pair on $`\mathsf H^M`$: $`\zeta_M`$ is a $`2\pi M`$-periodic complex space-time white noise
whose real and imaginary parts are independent real white noises of unit intensity,
$`\mathbb E[\zeta_M(h)\overline{\zeta_M(g)}]=2\langle h,g\rangle_{\mathsf H^M}`$, $`\mathbb E[\zeta_M(h)\zeta_M(g)]=0`$.

(b) (Agreement, L1067–1071.) If $`h\in H_{\mathbb C}`$ vanishes a.e. outside $`(0,\infty)\times[-\pi L,\pi L]`$ and $`M\ge L`$, then
$`J_MP_Mh=h`$ and $`\zeta_M(P_Mh)=\zeta(h)`$. In particular, for $`K\ge L`$ the noises $`\zeta_K,\zeta_L`$ agree with $`\zeta`$ and with
each other on $`(0,\infty)\times[-\pi L,\pi L]`$.

(c) (Uniqueness of the periodic noise agreeing with $`\zeta`$.) If $`\zeta'`$ is a family indexed by $`\mathsf H^M_{\mathbb C}`$ with
$`\zeta'(P_Mh)=\zeta(h)`$ a.s. for every $`h`$ vanishing outside $`(0,\infty)\times[-\pi M,\pi M)`$, then $`\zeta'(h)=\zeta_M(h)`$ a.s.
for every $`h\in \mathsf H^M_{\mathbb C}`$.

(d) (Translation invariance, L747.) For $`a\in\mathbb R`$ and $`s\ge0`$, the families
$`(\zeta_M(h(\cdot,\cdot+a)))_{h\in \mathsf H^M_{\mathbb C}}`$ and $`(\zeta_M(T_sh))_{h\in \mathsf H^M_{\mathbb C}}`$ have the same finite-dimensional
laws as $`(\zeta_M(h))_{h\in \mathsf H^M_{\mathbb C}}`$.

*Proof.* (a) $`J_M`$ is an isometry, so the covariances are those of an isonormal pair; Lemma S1.2. (b) For $`M\ge L`$ the
translates $`h(\cdot,\cdot+2\pi mM)`$, $`m\neq0`$, vanish a.e. on $`(0,\infty)\times(-\pi M,\pi M)`$, since
$`[-\pi L,\pi L]-2\pi mM`$ meets $`(-\pi M,\pi M)`$ in at most an endpoint; hence $`J_MP_Mh=h`$ a.e. (c) Every
$`h\in \mathsf H^M_{\mathbb C}`$ equals $`P_M(J_Mh)`$, and $`J_Mh`$ vanishes outside $`(0,\infty)\times[-\pi M,\pi M)`$; so
$`\zeta'(h)=\zeta(J_Mh)=\zeta_M(h)`$. (d) The maps $`h\mapsto h(\cdot,\cdot+a)`$ (integral over a period of a periodic function
is translation invariant) and $`T_s`$ are isometries of $`\mathsf H^M_{\mathbb C}`$; the families are complex Gaussian families whose
two complex covariances, hence all real covariances of real and imaginary parts, agree; SF2(a). $`\square`$

*Remark (scope of the realization).* The paper speaks of "a" periodic white noise $`\zeta_L`$ (L526, L590, L738) and,
for the coupling, of the periodic noises agreeing with a common $`\zeta`$ (L1069–1070). Every statement about a single
volume concerns laws, which by Lemma S1.7(a) and SF2(a) do not depend on the realization; the coupling is the
paper's own construction, which Lemma S1.7(b), (c) make precise. So realizing all $`\zeta_M`$ from one isonormal pair
loses no generality.

---

## 2. The massive heat semigroup

**Lemma S2.1 (free kernel).** For $`t,s\gt 0`$:
(a) $`g_t\gt 0`$, $`\int g_t=1`$, $`g_t*g_s=g_{t+s}`$, $`\partial_tg_t=\partial_x^2g_t`$; hence $`q_t*q_s=q_{t+s}`$, $`\int q_t=e^{-t}`$.
(b) $`\int|\partial_xg_t|=(\pi t)^{-1/2}`$ and $`\int|\partial_x^2g_t|\le t^{-1}`$.
(c) $`\int g_t(x-y)e^{iny}\,\mathrm dy=e^{-tn^2}e^{inx}`$ for $`n\in\mathbb R`$; hence $`\int q_t(x-y)e^{iny}\mathrm dy=e^{-t\langle n\rangle^2}e^{inx}`$.
(d) For $`k\in\mathbb N_0`$ there is $`C_k`$ with $`|\partial_x^kg_t(w)|\le C_kt^{-(1+k)/2}e^{-w^2/(8t)}`$; and
$`\partial_t^a\partial_x^bg_t=\partial_x^{2a+b}g_t`$.

*Proof.* (a), (c): SF8 ($`g`$ is even). (b): $`\partial_xg_t(w)=-\frac w{2t}g_t(w)`$, so
$`\int|\partial_xg_t|=\frac1t\int_0^\infty wg_t=\frac1t(4\pi t)^{-1/2}\,2t=(\pi t)^{-1/2}`$; $`\partial_x^2g_t=(\frac{w^2}{4t^2}-\frac1{2t})g_t`$, so
$`\int|\partial_x^2g_t|\le\frac{2t}{4t^2}+\frac1{2t}=\frac1t`$. (d): $`g_t(w)=t^{-1/2}g_1(wt^{-1/2})`$ and
$`\partial^kg_1(u)=P_k(u)e^{-u^2/4}`$ with a polynomial $`P_k`$, and $`\sup_u|P_k(u)|e^{-u^2/8}\lt \infty`$; the second claim follows from
$`\partial_tg=\partial_x^2g`$. $`\square`$

**Lemma S2.2 (periodized kernel).** Let $`M\gt 0`$.
(a) The series defining $`H^M_t(x,y)`$ converges absolutely and locally uniformly on $`(0,\infty)\times\mathbb R^2`$ together
with all derivatives; $`H^M`$ is $`C^\infty`$ and positive there, $`H^M_t(x,y)=H^M_t(y,x)`$ depends only on $`x-y`$, is
$`2\pi M`$-periodic in $`x`$ and in $`y`$, and $`\partial_tH^M=\partial_x^2H^M-H^M`$.
(b) (Unfolding.) For bounded measurable $`2\pi M`$-periodic $`f`$:
$`\int_{\mathbb R}q_t(x-y)f(y)\,\mathrm dy=\int_{-\pi M}^{\pi M}H^M_t(x,y)f(y)\,\mathrm dy`$.
(c) $`\int_{-\pi M}^{\pi M}H^M_t(x,y)\overline{e_n(y)}\,\mathrm dy=e^{-t\lambda_n}\overline{e_n(x)}`$ and
$`H^M_t(x,y)=(2\pi M)^{-1}\sum_{n\in\mathbb Z_M}e^{-t\lambda_n}e^{in(x-y)}`$, absolutely and uniformly convergent.
(d) $`\int_{-\pi M}^{\pi M}H^M_t(x,y)\,\mathrm dy=e^{-t}`$;
$`\int_{-\pi M}^{\pi M}H^M_t(x,y)H^M_s(y,y')\,\mathrm dy=H^M_{t+s}(x,y')`$;
$`\int_{-\pi M}^{\pi M}H^M_t(x,y)H^M_s(x',y)\,\mathrm dy=H^M_{t+s}(x,x')=(2\pi M)^{-1}\sum_ne^{-(t+s)\lambda_n}e^{in(x-x')}`$.

*Proof.* (a) For $`|x-y|\le R`$, $`t\in[t_0,t_1]\subseteq(0,\infty)`$ and $`2\pi|m|M\ge2R`$, Lemma S2.1(d) bounds the
$`k`$-th derivative of the $`m`$-th term by $`C_kt_0^{-(1+k)/2}e^{-(\pi mM)^2/(8t_1)}`$, which is summable. Periodicity:
shift $`m`$; symmetry: $`q_t`$ is even and $`m\mapsto-m`$; the heat equation termwise. (b) Split $`\mathbb R`$ into the intervals
$`[-\pi M,\pi M)+2\pi mM`$, substitute and use periodicity of $`f`$; the exchange of sum and integral is Tonelli
($`\int q_t|f|\lt \infty`$). (c) By (b) with $`f=\overline{e_n}`$ and Lemma S2.1(c),
$`\int H^M_t(x,y)\overline{e_n(y)}\mathrm dy=(2\pi M)^{-1/2}e^{-t\lambda_n}e^{-inx}`$. Since
$`\sum_ne^{-t\lambda_n}\lt \infty`$, SF1 gives $`H^M_t(x,\cdot)=\sum_ne^{-t\lambda_n}\overline{e_n(x)}e_n`$ uniformly, which is the
formula (symmetrize $`n\mapsto-n`$). (d) The first identity is (b) with $`f=1`$. For the second, (b) with
$`f=H^M_s(\cdot,y')`$ gives $`\int_{\mathbb R}q_t(x-y)\sum_mq_s(y-y'+2\pi mM)\mathrm dy=\sum_mq_{t+s}(x-y'+2\pi mM)`$ (Tonelli,
Lemma S2.1(a)). The third follows from the second and symmetry, and (c). $`\square`$

**Lemma S2.3 (the semigroups on $`X`$).** Let $`b\in\mathbb R`$.
(a) $`S_b(t)X\subseteq X`$, $`\|S_b(t)f\|\le e^{-bt}\|f\|`$, $`S_b(t)S_b(s)=S_b(t+s)`$; $`S_b(t)`$ preserves positivity and
$`|S_b(t)f|\le S_b(t)|f|`$; $`S_b(t)`$ commutes with $`\tau_a`$ and with $`\rho_\varepsilon*`$; $`(t,f)\mapsto S_b(t)f`$ is continuous
$`[0,\infty)\times X\to X`$.
(b) $`S_b(t)C_{{\rm per},M}\subseteq C_{{\rm per},M}`$, and for $`f\in C_{{\rm per},M}`$:
$`(S_b(t)f)(x)=e^{(1-b)t}\int_{-\pi M}^{\pi M}H^M_t(x,y)f(y)\,\mathrm dy`$. For $`b=1`$ this is the paper's
$`e^{t(\Delta-1)}`$ on $`\mathbb T_M`$: $`\widehat{S(t)f}(n)=e^{-t\lambda_n}\widehat f(n)`$ and $`S(t)e_n=e^{-t\lambda_n}e_n`$.
(c) For $`t\gt 0`$ and bounded measurable $`f`$, $`S_b(t)f\in C^\infty`$ with $`\partial^kS_b(t)f=e^{-bt}(\partial^kg_t)*f`$ and
$`\|\partial_xS_b(t)f\|\le e^{-bt}(\pi t)^{-1/2}\|f\|_\infty`$. If $`f\in X`$ is $`C^1`$ with $`f'\in X`$, then
$`\partial_xS_b(t)f=S_b(t)f'`$ ($`t\ge0`$).
(d) If $`f\in X`$ is $`C^2`$ with $`f',f''\in X`$, then $`t\mapsto S_b(t)f`$ is $`C^1([0,\infty);X)`$ with derivative
$`S_b(t)(f''-bf)=\partial_x^2S_b(t)f-bS_b(t)f`$.

*Proof.* (a) Convolution with the positive integrable kernel $`e^{-bt}g_t`$; uniform continuity is preserved since
$`|S_b(t)f(x)-S_b(t)f(x')|\le e^{-bt}\sup_w|f(x-w)-f(x'-w)|`$. Semigroup: Lemma S2.1(a). Strong continuity at $`0`$:
$`\|S_b(t)f-f\|\le e^{-bt}\sup_x\int g_t(w)|f(x-w)-f(x)|\mathrm dw+|e^{-bt}-1|\|f\|\to0`$ (split $`|w|\le\delta`$, $`|w|\gt \delta`$; uniform
continuity of $`f`$). Joint continuity: $`\|S_b(t)f-S_b(t')f'\|\le e^{|b|(t\vee t')}\|f-f'\|+\|S_b(t\wedge t')(S_b(|t-t'|)f'-f')\|`$.
Commutations: Fubini. (b) Translation invariance gives periodicity; the formula is Lemma S2.2(b); the multiplier is
Lemma S2.2(c) and Fubini. (c) Differentiation under the integral sign with Lemma S2.1(b), (d) as domination; the last
claim by differentiating $`f`$ under the integral. (d) For $`t\gt 0`$, differentiating under the integral (domination by
Lemma S2.1(d), locally uniformly in $`t\gt 0`$) and integrating by parts twice (boundary terms vanish since $`g_t,\partial g_t`$
decay and $`f,f'`$ are bounded): $`\partial_t(S_b(t)f)(x)=e^{-bt}[(\partial_x^2g_t)*f-bg_t*f](x)=(S_b(t)(f''-bf))(x)`$. Hence
$`S_b(t)f-S_b(\varepsilon)f=\int_\varepsilon^tS_b(r)(f''-bf)\mathrm dr`$ pointwise, hence in $`X`$ (continuous integrand); let
$`\varepsilon\downarrow0`$ with (a). The last identity is (c). $`\square`$

**Lemma S2.4 (Duhamel operator).** Let $`b\in\mathbb R`$, $`T\gt 0`$. For $`G\in C([0,T];X)`$ put
$`\mathcal D_bG(t):=\int_0^tS_b(t-s)G(s)\,\mathrm ds`$ (Riemann integral in $`X`$ of a continuous function, Lemma S2.3(a);
pointwise $`\mathcal D_bG(t,x)=\int_0^t(S_b(t-s)G(s))(x)\,\mathrm ds`$).
(a) $`\mathcal D_bG\in C([0,T];X)`$, $`\|\mathcal D_bG(t)\|\le\int_0^te^{-b(t-s)}\|G(s)\|\mathrm ds\le te^{|b|t}\|G\|_T`$; for $`s+t\le T`$:
$`\mathcal D_bG(s+t)=S_b(t)\mathcal D_bG(s)+\mathcal D_b[G(s+\cdot)](t)`$.
(b) $`G\ge0`$ implies $`\mathcal D_bG\ge0`$; $`|\mathcal D_bG|\le \mathcal D_b|G|`$.
(c) $`\rho_\varepsilon*\mathcal D_bG=\mathcal D_b(\rho_\varepsilon*G)`$, $`\tau_a\mathcal D_bG=\mathcal D_b(\tau_aG)`$; if $`G(t)\in C_{{\rm per},M}`$ for all $`t`$, then
$`\mathcal D_bG(t)\in C_{{\rm per},M}`$.
(d) If $`\partial_xG`$ exists and belongs to $`C([0,T];X)`$, then $`\partial_x\mathcal D_bG=\mathcal D_b(\partial_xG)`$.
(e) For $`f\in X`$: $`\rho_\varepsilon*f\in C^\infty`$, $`(\rho_\varepsilon*f)^{(k)}=\rho_\varepsilon^{(k)}*f\in X`$, $`\|\rho_\varepsilon*f-f\|\to0`$. For
$`G\in C([0,T];X)`$: $`\partial_x^k(\rho_\varepsilon*G)=\rho^{(k)}_\varepsilon*G\in C([0,T];X)`$ and $`\|\rho_\varepsilon*G-G\|_T\to0`$.

*Proof.* (a) Substituting, $`\mathcal D_bG(t)=\int_0^tS_b(r)G(t-r)\mathrm dr`$, so for $`t'\le t`$:
$`\|\mathcal D_bG(t)-\mathcal D_bG(t')\|\le(t-t')e^{|b|T}\|G\|_T+Te^{|b|T}\sup_{|u-u'|\le t-t'}\|G(u)-G(u')\|`$, which tends to $`0`$ by uniform
continuity of $`G`$ on $`[0,T]`$. The bound is Lemma S2.3(a); the splitting follows from $`S_b(t)S_b(s-r)=S_b(s+t-r)`$ and the
substitution $`r=s+r'`$ on $`[s,s+t]`$. (b), (c): Lemma S2.3(a), (b), and invariance of the closed subspace
$`C_{{\rm per},M}`$. (d) With $`\delta_h:=(\tau_h-I)/h`$,
$`\delta_hG(s,x)-\partial_xG(s,x)=h^{-1}\int_0^h(\partial_xG(s,x+u)-\partial_xG(s,x))\mathrm du`$, which tends to $`0`$ uniformly on
$`[0,T]\times\mathbb R`$ because $`\partial_xG`$ is uniformly continuous there. By (a), (c), $`\delta_h\mathcal D_bG=\mathcal D_b(\delta_hG)\to \mathcal D_b(\partial_xG)`$
uniformly. (e) Standard; the uniform convergence uses the uniform continuity of $`G`$ on $`[0,T]\times\mathbb R`$. $`\square`$

**Lemma S2.5 (classical regularity for data smooth in $`x`$).** Let $`b\in\mathbb R`$, $`T\gt 0`$, $`f\in X`$ of class $`C^2`$ with
$`f',f''\in X`$, and $`G\in C([0,T];X)`$ such that $`\partial_xG,\partial_x^2G`$ exist and belong to $`C([0,T];X)`$. Then
$`u:=S_b(\cdot)f+\mathcal D_bG`$ has partial derivatives $`\partial_tu`$ (one-sided at $`t=0,T`$), $`\partial_xu`$, $`\partial_x^2u`$ on
$`[0,T]\times\mathbb R`$, all in $`C([0,T];X)`$, and $`\partial_tu=\partial_x^2u-bu+G`$.

*Proof.* By Lemma S2.3(c) and S2.4(d), $`\partial_x^ku=S_b(\cdot)f^{(k)}+\mathcal D_b(\partial_x^kG)`$, $`k=1,2`$. The time derivative of
$`S_b(\cdot)f`$ is Lemma S2.3(d). For the Duhamel term, Lemma S2.3(d) applied to each $`G(s)`$ gives
$`S_b(\tau)G(s)=G(s)+\int_0^\tau S_b(r)A(s)\mathrm dr`$ with $`A:=\partial_x^2G-bG\in C([0,T];X)`$. Hence, with
$`\Gamma(r,s):=S_b(r)A(s)`$ (continuous on $`[0,T]^2`$ into $`X`$) and the change of variables $`(r,s)\mapsto(r+s,s)`$,
```math
\mathcal D_bG(t)=\int_0^tG(s)\,\mathrm ds+\iint_{r,s\ge0,\ r+s\le t}\Gamma(r,s)\,\mathrm dr\,\mathrm ds
=\int_0^tG(s)\,\mathrm ds+\int_0^t\mathcal D_bA(u)\,\mathrm du.
```
Both integrands are continuous into $`X`$, so $`\partial_t\mathcal D_bG=G+\mathcal D_bA=G+\partial_x^2\mathcal D_bG-b\mathcal D_bG`$. $`\square`$

**Lemma S2.6 (weak maximum principle for bounded subsolutions).** Let $`b\in\mathbb R`$, $`T\gt 0`$, and
$`w:[0,T]\times\mathbb R\to\mathbb R`$ bounded and continuous such that, on $`(0,T]\times\mathbb R`$, $`w(t,\cdot)\in C^2(\mathbb R)`$, $`\partial_tw`$
exists (left derivative at $`T`$), and $`\partial_tw-\partial_x^2w+bw\le0`$; and $`w(0,\cdot)\le0`$. Then $`w\le0`$.

*Proof.* $`f:=e^{bt}w`$ satisfies $`\partial_tf-\partial_x^2f\le0`$ on $`(0,T]\times\mathbb R`$, $`f(0,\cdot)\le0`$, $`|f|\le m_f`$. Fix $`\delta\gt 0`$ and
put $`g:=f-\delta(1+x^2+3t)`$; then $`\partial_tg-\partial_x^2g\le-\delta\lt 0`$ on $`(0,T]\times\mathbb R`$, $`g(0,\cdot)\le-\delta`$, and $`g\lt 0`$
for $`|x|\ge R`$, where $`\delta(1+R^2)\gt m_f`$. If $`A:=\{(t,x)\in[0,T]\times[-R,R]:g(t,x)\ge0\}`$ were nonempty, let
$`t_0:=\min\{t:(t,x)\in A\}\gt 0`$ and $`(t_0,x_0)\in A`$. Then $`g\lt 0`$ on $`[0,t_0)\times\mathbb R`$, hence $`g(t_0,\cdot)\le0`$ by continuity, so
$`g(t_0,x_0)=0=\max g(t_0,\cdot)`$; thus $`\partial_x^2g(t_0,x_0)\le0`$ and $`\partial_tg(t_0,x_0)\ge0`$ (left difference quotients
are positive), contradicting $`\partial_tg-\partial_x^2g\lt 0`$. So $`g\lt 0`$; let $`\delta\downarrow0`$. $`\square`$

**Lemma S2.7 (Kato–Duhamel inequality).** Let $`a\in\mathbb R`$, $`T\gt 0`$, $`r_0\in X`$, $`G\in C([0,T];X)`$, and
$`r:=S_a(\cdot)r_0+\mathcal D_aG\in C([0,T];X)`$, the mild solution of $`(\partial_t+a-\partial_x^2)r=G`$, $`r(0)=r_0`$. Then for all
$`(t,x)\in[0,T]\times\mathbb R`$:
```math
|r(t,x)|^2\le\big[S_{2a}(t)|r_0|^2\big](x)+\Big[\mathcal D_{2a}\big(2\mathrm{Re}(\bar rG)\big)\Big](t,x).
```

*Proof.* For $`\varepsilon\gt 0`$ let $`r_\varepsilon:=\rho_\varepsilon*r=S_a(\cdot)f_\varepsilon+\mathcal D_aG_\varepsilon`$ with $`f_\varepsilon:=\rho_\varepsilon*r_0`$,
$`G_\varepsilon:=\rho_\varepsilon*G`$ (Lemma S2.4(c)). By Lemmas S2.4(e) and S2.5, $`r_\varepsilon`$ is classical,
$`\partial_tr_\varepsilon=\partial_x^2r_\varepsilon-ar_\varepsilon+G_\varepsilon`$, with $`\partial_tr_\varepsilon,\partial_xr_\varepsilon,\partial_x^2r_\varepsilon\in C([0,T];X)`$. Hence
$`\chi_\varepsilon:=|r_\varepsilon|^2`$ is $`C^1`$ in $`t`$ and $`C^2`$ in $`x`$ and
```math
\partial_t\chi_\varepsilon-\partial_x^2\chi_\varepsilon=2\mathrm{Re}\big(\bar r_\varepsilon(\partial_t-\partial_x^2)r_\varepsilon\big)-2|\partial_xr_\varepsilon|^2
=-2a\chi_\varepsilon+h_\varepsilon-2|\partial_xr_\varepsilon|^2,\qquad h_\varepsilon:=2\mathrm{Re}(\bar r_\varepsilon G_\varepsilon).
```
$`h_\varepsilon`$ and its first two $`x`$-derivatives lie in $`C([0,T];X)`$ (product rule), and $`|f_\varepsilon|^2`$ is $`C^2`$ with derivatives
in $`X`$. By Lemma S2.5, $`u_\varepsilon:=S_{2a}(\cdot)|f_\varepsilon|^2+\mathcal D_{2a}h_\varepsilon`$ is classical with
$`\partial_tu_\varepsilon-\partial_x^2u_\varepsilon+2au_\varepsilon=h_\varepsilon`$. So $`w:=\chi_\varepsilon-u_\varepsilon`$ is bounded, continuous, classical,
$`w(0)=0`$ and $`\partial_tw-\partial_x^2w+2aw=-2|\partial_xr_\varepsilon|^2\le0`$; Lemma S2.6 gives $`\chi_\varepsilon\le u_\varepsilon`$. As $`\varepsilon\to0`$,
$`r_\varepsilon\to r`$ and $`G_\varepsilon\to G`$ uniformly on $`[0,T]\times\mathbb R`$ (Lemma S2.4(e)), so $`\chi_\varepsilon\to|r|^2`$,
$`|f_\varepsilon|^2\to|r_0|^2`$ and $`h_\varepsilon\to2\mathrm{Re}(\bar rG)`$ uniformly, and $`u_\varepsilon`$ converges uniformly to the right-hand
side by Lemmas S2.3(a), S2.4(a). $`\square`$

**Lemma S2.8 (kernel identity against test functions).** Let $`b\in\mathbb R`$ and $`\phi\in C_c^\infty([0,\infty)\times\mathbb R;\mathbb C)`$
(smooth up to $`t=0`$). Put $`\mathcal L\phi:=-\partial_t\phi-\partial_x^2\phi+b\phi`$. For all $`r\ge0`$, $`y\in\mathbb R`$:
```math
\int_0^\infty\!\!\int_{\mathbb R}e^{-b\tau}g_\tau(x-y)\,(\mathcal L\phi)(r+\tau,x)\,\mathrm dx\,\mathrm d\tau=\phi(r,y),
```
the integral converging absolutely.

*Proof.* $`\Phi(\tau):=(S_b(\tau)\phi(r+\tau,\cdot))(y)`$ is continuous on $`[0,\infty)`$ (Lemma S2.3(a)), $`\Phi(0)=\phi(r,y)`$,
and $`\Phi=0`$ for $`\tau\ge\tau_1`$ (support). For $`\tau\gt 0`$, Lemma S2.3(d) and the continuity of
$`\sigma\mapsto\partial_t\phi(r+\sigma)\in X`$ give
$`\Phi'(\tau)=(S_b(\tau)[\partial_x^2\phi-b\phi+\partial_t\phi](r+\tau))(y)=-(S_b(\tau)(\mathcal L\phi)(r+\tau))(y)`$, which is bounded.
Hence $`\phi(r,y)=-\int_0^{\tau_1}\Phi'=\int_0^\infty(S_b(\tau)(\mathcal L\phi)(r+\tau))(y)\,\mathrm d\tau`$, and absolute
convergence holds since $`\int g_\tau=1`$ and $`\mathcal L\phi`$ is bounded with compact support. $`\square`$

---

## 3. The linear object

**Definition S3.1 (kernels).** For $`M\gt 0`$ and $`(t,x)\in[0,\infty)\times\mathbb R`$ let
```math
k^M_{t,x}(r,y):=\mathbf 1_{0\lt r\lt t}\,\mathbf 1_{[-\pi M,\pi M)}(y)\,H^M_{t-r}(x,y),\qquad(r,y)\in(0,\infty)\times\mathbb R .
```
So $`k^M_{0,x}=0`$, and $`\zeta(k^M_{t,x})=\zeta_M(\mathbf 1_{r\lt t}H^M_{t-r}(x,\cdot))`$: the formal
$`\int_0^t\!\int_{\mathbb T_M}H^M_{t-r}(x,y)\zeta_M(r,y)\,\mathrm dy\,\mathrm dr`$, i.e. the zero-initialized stochastic convolution of
L528–535 divided by $`\sqrt2`$. We write $`k=k^M`$ when $`M`$ is fixed.

**Lemma S3.2 (kernel bounds; replaces the Itô isometry computation of L605–611).** Let $`M\gt 0`$, $`s,t\ge0`$,
$`x,y,a\in\mathbb R`$. Then $`k_{t,x}\in H`$ and:
(a) $`\langle k_{t,x},k_{s,y}\rangle=\int_0^{t\wedge s}H^M_{t+s-2r}(x,y)\,\mathrm dr =(2\pi M)^{-1}\sum_{n\in\mathbb Z_M}e^{in(x-y)}\,\dfrac{e^{-|t-s|\lambda_n}-e^{-(t+s)\lambda_n}}{2\lambda_n}`$.
(b) $`\|k_{t,x}\|^2\le(4\pi)^{-1}(M^{-1}+\pi)`$.
(c) $`\|k_{t,x}-k_{s,y}\|^2\le(2\pi)^{-1}(M^{-1}+4)\big(2|t-s|^{1/2}+4|x-y|\big)`$.
(d) $`k_{t,x+2\pi M}=k_{t,x}`$ and $`\langle k_{t,x+a},k_{s,y+a}\rangle=\langle k_{t,x},k_{s,y}\rangle`$.
(e) $`(t,x)\mapsto k_{t,x}`$ is continuous $`[0,\infty)\times\mathbb R\to H`$.
In particular, for $`M\ge1`$: $`4\|k_{t,x}\|^2\le2`$ and $`4\|k_{t,x}-k_{s,y}\|^2\le16(|t-s|^{1/2}+|x-y|)`$.

*Proof.* We use the elementary Riemann-sum bound: for $`g:[0,\infty)\to[0,\infty)`$ nonincreasing,
$`M^{-1}\sum_{k\in\mathbb Z}g(|k|/M)\le M^{-1}g(0)+2\int_0^\infty g`$ (for $`k\ge1`$, $`M^{-1}g(k/M)\le\int_{(k-1)/M}^{k/M}g`$).

(a) For $`s\le t`$, Lemma S2.2(d) (third identity) gives
$`\langle k_{t,x},k_{s,y}\rangle=\int_0^s\int_{-\pi M}^{\pi M}H_{t-r}(x,y')H_{s-r}(y,y')\,\mathrm dy'\mathrm dr=\int_0^sH_{t+s-2r}(x,y)\,\mathrm dr`$;
insert the series of Lemma S2.2(c) and integrate termwise (Fubini: $`\sum_n\int_0^se^{-(t+s-2r)\lambda_n}\mathrm dr\le\sum_n(2\lambda_n)^{-1}\lt \infty`$).
(b) By (a), $`\|k_{t,x}\|^2=(2\pi M)^{-1}\sum_n(1-e^{-2t\lambda_n})/(2\lambda_n)\le(4\pi)^{-1}M^{-1}\sum_n\lambda_n^{-1}`$, and the
Riemann bound with $`g(u)=(1+u^2)^{-1}`$ gives $`M^{-1}\sum_n\lambda_n^{-1}\le M^{-1}+\pi`$.
(c) Let $`s\le t`$. Then $`\|k_{t,x}-k_{s,y}\|^2=I+II`$ with $`I:=\int_s^t\int|H_{t-r}(x,y')|^2\mathrm dy'\mathrm dr`$ and
$`II:=\int_0^s\int|H_{t-r}(x,y')-H_{s-r}(y,y')|^2\mathrm dy'\mathrm dr`$ (inner integrals over $`[-\pi M,\pi M)`$). As in (b),
$`I=(2\pi M)^{-1}\sum_n\frac{1-e^{-2(t-s)\lambda_n}}{2\lambda_n}\le(2\pi M)^{-1}\sum_n\min(t-s,\lambda_n^{-1})`$. By Parseval (SF1,
Lemma S2.2(c)), with $`\beta:=e^{-(s-r)\lambda_n}`$ and $`\delta:=e^{-(t-s)\lambda_n}`$,
```math
II=(2\pi M)^{-1}\sum_n\int_0^s\beta^2\big|\delta e^{in(x-y)}-1\big|^2\mathrm dr
\le(2\pi M)^{-1}\sum_n\lambda_n^{-1}\Big[(1-\delta)^2+|e^{in(x-y)}-1|^2\Big],
```
using $`|\delta e^{i\vartheta}-1|^2\le2(1-\delta)^2+2|e^{i\vartheta}-1|^2`$ and $`\int_0^s\beta^2\le(2\lambda_n)^{-1}`$. Since
$`(1-\delta)^2\le\min(1,(t-s)\lambda_n)`$ and $`|e^{i\vartheta}-1|^2\le\min(4,\vartheta^2)`$, and $`n^2\le\lambda_n`$,
```math
I+II\le(2\pi M)^{-1}\sum_n\Big[2\min(\lambda_n^{-1},|t-s|)+4\min(\lambda_n^{-1},|x-y|^2)\Big].
```
For $`h\gt 0`$ the Riemann bound with $`g(u)=\min((1+u^2)^{-1},h)`$, together with $`\min(1,h)\le h^{1/2}`$ and
$`\int_0^\infty\min(u^{-2},h)\mathrm du=2h^{1/2}`$, gives $`M^{-1}\sum_n\min(\lambda_n^{-1},h)\le(M^{-1}+4)h^{1/2}`$. Apply it with
$`h=|t-s|`$ and $`h=|x-y|^2`$. (d) The formula (a) depends on $`x,y`$ only through $`x-y`$; $`H^M`$ is periodic in $`x`$.
(e) follows from (c). The last statement: $`(1+\pi)/\pi\le2`$ and $`4\cdot\frac5{2\pi}(2a+4b)\le16(a+b)`$. $`\square`$

*Remark.* The bounds hold for all times $`s,t\ge0`$ and uniformly in $`M\ge1`$; the paper states them on $`[0,1]\times[-2,2]`$
and $`[0,4]\times\mathbb R`$ for $`M\ge10`$ (L605–611, L1172–1178). The paper's "Itô isometry for the Fourier modes" is the
Wiener isometry (Lemma S1.2(b)) combined with Parseval for the deterministic kernel.

**Lemma S3.3 (Gaussian maximal inequality).** Let $`N\ge1`$ and let $`Y_1,\dots,Y_N`$ be complex random variables such that
each $`(\mathrm{Re}Y_i,\mathrm{Im}Y_i)`$ is a centred Gaussian vector and $`\mathbb E|Y_i|^2\le\sigma^2`$. Then for every
$`q\ge1`$: $`\|\max_i|Y_i|\|_q\le6\sigma\sqrt{q+\log N}`$.

*Proof.* Let $`\varrho:=\max(q,\log N)\ge1`$ and $`k:=\lceil\varrho/2\rceil`$. For a centred real Gaussian $`\xi`$ of variance $`v`$,
SF2(c) gives $`\|\xi\|_\varrho\le\|\xi\|_{2k}\le\sqrt v\,(2k-1)^{1/2}\le\sqrt{2\varrho v}`$, since $`2k-1\le\varrho+1\le2\varrho`$. Hence
$`\|Y_i\|_\varrho\le\sqrt{2\varrho}\,(\|\mathrm{Re}Y_i\|_2+\|\mathrm{Im}Y_i\|_2)\le2\sigma\sqrt\varrho`$, and
$`\|\max_i|Y_i|\|_q\le\|\max_i|Y_i|\|_\varrho\le\big(\sum_i\mathbb E|Y_i|^\varrho\big)^{1/\varrho}\le N^{1/\varrho}2\sigma\sqrt\varrho\le2e\sigma\sqrt{q+\log N}`$. $`\square`$

**Lemma S3.4 (Gaussian chaining on a parabolic box).** Let $`Q=[t_0,t_0+1]\times[x_0,x_0+1]`$ with $`t_0\ge0`$, let
$`G_m:=\{(t_0+i4^{-m},x_0+j2^{-m}):0\le i\le4^m,\ 0\le j\le2^m\}`$ ($`m\in\mathbb N_0`$) and $`D_Q:=\bigcup_mG_m`$. Let
$`(X(d))_{d\in D_Q}`$ be a complex Gaussian family and $`A\gt 0`$ with
```math
\mathbb E|X(t_0,x_0)|^2\le A,\qquad\mathbb E|X(t,x)-X(t',x')|^2\le A\big(|t-t'|^{1/2}+|x-x'|\big)\quad\text{for all }(t,x),(t',x')\in D_Q .
```
There is a universal constant $`C_0`$ ($`C_0\le150`$ works) such that:
(a) $`\|\sup_{D_Q}|X|\|_q\le C_0\sqrt{Aq}`$ for every $`q\ge1`$;
(b) $`\mathbb P(\sup_{D_Q}|X|\ge eC_0\sqrt{A\lambda})\le e^{-\lambda}`$ for every $`\lambda\ge1`$;
(c) almost surely $`X`$ is uniformly continuous on $`D_Q`$.

*Proof.* For $`m\ge0`$ and $`d=(t,x)\in G_{m+1}`$ let $`\pi_m(d)\in G_m`$ be obtained by rounding $`t-t_0`$ down to
$`4^{-m}\mathbb Z`$ and $`x-x_0`$ down to $`2^{-m}\mathbb Z`$. Then $`|t-\pi_m(d)_t|\lt 4^{-m}`$, $`|x-\pi_m(d)_x|\lt 2^{-m}`$, so
$`\mathbb E|X(d)-X(\pi_md)|^2\le2A2^{-m}`$. Let $`Y_m:=\max_{d\in G_{m+1}}|X(d)-X(\pi_md)|`$ and $`Y_{-1}:=\max_{c\in G_0}|X(c)|`$.
Since $`\sharp G_n\le(2\cdot4^n)(2\cdot2^n)=2^{3n+2}`$ and $`\mathbb E|X(c)|^2\le2A\cdot2+2A=6A`$ for the four corners $`c\in G_0`$,
Lemma S3.3 gives, for $`q\ge1`$ (using $`\sqrt{q+a}\le\sqrt q\sqrt{1+a}`$):
```math
\|Y_{-1}\|_q\le6\sqrt{6A}\sqrt{q+\log4},\qquad\|Y_m\|_q\le6\sqrt{2A}\,2^{-m/2}\sqrt{q+(3m+5)\log2}.
```
Every $`d\in G_n`$ is joined to $`G_0`$ by the chain $`d,\pi_{n-1}(d),\pi_{n-2}\pi_{n-1}(d),\dots`$, so
$`\sup_{D_Q}|X|\le Y_{-1}+\sum_{m\ge0}Y_m`$, and Minkowski's inequality for the series (monotone convergence) gives (a)
with $`C_0:=6\sqrt6\sqrt{1+\log4}+6\sqrt2\sum_{m\ge0}2^{-m/2}\sqrt{1+(3m+5)\log2}\le150`$. (b) Markov's inequality with
$`q=\lambda`$: $`\mathbb P(\sup|X|\ge eC_0\sqrt{A\lambda})\le(C_0\sqrt{A\lambda}/(eC_0\sqrt{A\lambda}))^\lambda=e^{-\lambda}`$. (c) Call
$`d,d'\in G_n`$ neighbours if $`|t-t'|\le2\cdot4^{-n}`$ and $`|x-x'|\le2\cdot2^{-n}`$; there are at most $`25\cdot2^{3n+2}\le2^{3n+7}`$ ordered
pairs, each with $`\mathbb E|X(d)-X(d')|^2\le A(\sqrt2+2)2^{-n}\le4A2^{-n}`$. Let $`Y'_n`$ be the maximum of $`|X(d)-X(d')|`$ over neighbours in $`G_n`$ and
$`\Sigma_n:=\sum_{m\ge n}Y_m`$. By Lemma S3.3, $`\mathbb EY'_n`$ and $`\mathbb EY_m`$ are summable, so almost surely $`\sum_nY'_n\lt \infty`$ and
$`\sum_mY_m\lt \infty`$, hence $`Y'_n\to0`$ and $`\Sigma_n\to0`$. If $`d,d'\in D_Q`$ satisfy $`|t-t'|\le4^{-n}`$, $`|x-x'|\le2^{-n}`$, choose
$`k\ge n`$ with $`d,d'\in G_k`$ and let $`a,a'`$ be their ancestors in $`G_n`$ (rounding down directly to the $`G_n`$ grid, which
is the composition of the $`\pi_m`$). Rounding down moves each coordinate by less than one mesh of $`G_n`$, so $`|t_a-t_{a'}|\lt |t-t'|+4^{-n}\le2\cdot4^{-n}`$ and $`|x_a-x_{a'}|\lt |x-x'|+2^{-n}\le2\cdot2^{-n}`$: $`a,a'`$ are neighbours, and $`|X(d)-X(d')|\le2\Sigma_n+Y'_n`$. $`\square`$

**Definition S3.5 (extension map; the linear object of an isonormal pair).** Let $`M\gt 0`$. $`U_M\subseteq\mathbb C^D`$ is the set of
$`c=(c_d)_{d\in D}`$ such that (i) for every $`n\in\mathbb N`$, $`c`$ is uniformly continuous on $`D\cap([0,n]\times[-n,n])`$, and
(ii) its continuous extension $`\tilde c:[0,\infty)\times\mathbb R\to\mathbb C`$ (SF11, applied on each $`[0,n]\times[-n,n]`$)
belongs to $`\mathcal Z_M`$. Put $`\mathrm{Ext}_M(c):=\tilde c`$ for $`c\in U_M`$ and $`\mathrm{Ext}_M(c):=0`$ otherwise. For an isonormal pair
$`W'`$ with complex noise $`\zeta'`$ define
```math
z_M[W']:=\mathrm{Ext}_M\big((\sqrt2\,\zeta'(k^M_d))_{d\in D}\big).
```
$`U_M`$ is a Borel set of $`\mathbb C^D`$ (product $`\sigma`$-algebra) and $`\mathrm{Ext}_M:\mathbb C^D\to \mathcal Z_M`$ is Borel: (i) is a
countable combination of the closed cylinder conditions $`|c_d-c_{d'}|\le1/k`$; on the set defined by (i),
$`c\mapsto\tilde c(t,x)=\lim_jc_{d_j}`$ (for a fixed sequence $`d_j\to(t,x)`$ in $`D`$) is Borel; (ii) amounts to the countably
many conditions $`\tilde c(t,x+2\pi M)=\tilde c(t,x)`$, $`(t,x)\in(\mathbb Q\cap[0,\infty))\times\mathbb Q`$, and $`c_{(0,x)}=0`$,
$`x\in\mathbb D`$; and evaluations generate the Borel $`\sigma`$-algebra of $`C([0,\infty)\times\mathbb R;\mathbb C)`$ (SF5).

**Theorem S3.6 (the linear object).** Let $`M\gt 0`$, $`W'`$ an isonormal pair with complex noise $`\zeta'`$, $`z:=z_M[W']`$, and
$`A_M:=16\max(1,M^{-1})`$.
(a) $`z:\Omega\to \mathcal Z_M`$ is measurable with respect to $`\sigma(W'_j(k^M_d):j\in\{1,2\},d\in D)`$, and
$`\mathbb P\big((\sqrt2\zeta'(k^M_d))_d\in U_M\big)=1`$.
(b) For every $`(t,x)\in[0,\infty)\times\mathbb R`$: $`z(t,x)=\sqrt2\,\zeta'(k^M_{t,x})`$ a.s. Hence $`\{z(t,x)\}`$ is a complex
Gaussian family with $`\mathbb E[z(t,x)\overline{z(s,y)}]=4\langle k_{t,x},k_{s,y}\rangle`$ (Lemma S3.2(a)) and
$`\mathbb E[z(t,x)z(s,y)]=0`$; $`\mathrm{Re}z`$ and $`\mathrm{Im}z`$ are independent, each with covariance
$`2\langle k_{t,x},k_{s,y}\rangle`$.
(c) The law $`\mathfrak z_M:=\mathrm{Law}(z)`$, a Borel probability measure on $`\mathcal Z_M`$, does not depend on $`W'`$ or on the
probability space.
(d) For all $`s,t\ge0`$, $`x,y\in\mathbb R`$: $`\mathbb E|z(t,x)|^2\le A_M`$ and $`\mathbb E|z(t,x)-z(s,y)|^2\le A_M(|t-s|^{1/2}+|x-y|)`$.
For every box $`Q=[t_0,t_0+a]\times[x_0,x_0+b]`$ with $`t_0\ge0`$, $`x_0\in\mathbb R`$, $`a,b\in\mathbb N`$, every $`q\ge1`$ and
$`\lambda\ge1`$:
```math
\big\|\sup_Q|z|\big\|_q\le ab\,C_0\sqrt{A_Mq},\qquad\mathbb P\Big(\sup_Q|z|\ge eC_0\sqrt{A_M\lambda}\Big)\le ab\,e^{-\lambda}.
```
For $`M\ge1`$, $`A_M=16`$: these are the bounds of (S-Z), uniform in $`M\ge1`$.

*Proof.* Write $`c_d:=\sqrt2\zeta'(k_d)`$. (a) By Lemmas S1.2(b), (d) and S3.2(b), (c) (with $`M^{-1}+4\le5\max(1,M^{-1})`$),
on every unit box $`Q_{ij}=[i,i+1]\times[j,j+1]`$ ($`i\in\mathbb N_0`$, $`j\in\mathbb Z`$) the family $`(c_d)_{d\in D_{Q_{ij}}}`$ satisfies
the hypotheses of Lemma S3.4 with $`A=A_M`$. So almost surely $`c`$ is uniformly continuous on every $`D_{Q_{ij}}`$; the
continuous extensions agree on common edges (on which $`D`$ is dense) and define a continuous $`\tilde c`$ on
$`[0,\infty)\times\mathbb R`$; so (i) holds. As in (b) below, $`\tilde c(t,x)=\sqrt2\zeta'(k_{t,x})`$ a.s. for each $`(t,x)`$; since
$`k_{t,x+2\pi M}=k_{t,x}`$, almost surely $`\tilde c(t,x+2\pi M)=\tilde c(t,x)`$ for all rational $`(t,x)`$, hence for all $`(t,x)`$; and
$`c_{(0,x)}=\sqrt2\zeta'(0)=0`$ a.s. for each of the countably many $`x\in\mathbb D`$. So (ii) holds a.s. Measurability: $`\mathrm{Ext}_M`$ is Borel. (b) For $`d\in D`$, $`z(d)=c_d`$ on
$`\{c\in U_M\}`$. For general $`(t,x)`$ take $`d_j\to(t,x)`$ in $`D`$: $`z(d_j)\to z(t,x)`$ for every $`\omega`$ (each $`z(\omega)`$ is
continuous), and $`c_{d_j}\to\sqrt2\zeta'(k_{t,x})`$ in $`L^2`$ (Lemmas S1.2(c), S3.2(e)), hence a.s. along a subsequence. The
covariance statements are Lemma S1.2(b), (d) (for complex Gaussian $`Y,Y'`$ with $`\mathbb E[YY']=0`$ and real
$`\mathbb E[Y\overline{Y'}]=:\sigma_{YY'}`$ one has $`\mathbb E[\mathrm{Re}Y\mathrm{Re}Y']=\mathbb E[\mathrm{Im}Y\mathrm{Im}Y']=\sigma_{YY'}/2`$ and
$`\mathbb E[\mathrm{Re}Y\mathrm{Im}Y']=0`$). (c) The law of $`(c_d)_{d\in D}`$ on $`\mathbb C^D`$ is determined by its finite-dimensional
laws ($`\pi`$-system of cylinders), which are centred Gaussian with covariances given by (b) (SF2(a)); hence
$`\mathfrak z_M=(\mathrm{Ext}_M)_*\mathrm{Law}((c_d)_d)`$ does not depend on $`W'`$. (d) The moment bounds are Lemma S3.2. $`Q`$ is
the union of $`ab`$ unit boxes $`Q'=[t',t'+1]\times[x',x'+1]`$, whose corners need not be dyadic. For each such $`Q'`$, apply
Lemma S3.4 to $`X(d):=z(d)`$, $`d\in D_{Q'}`$ (the parabolic grid based at the corner of $`Q'`$): by (b) this family is a.s.
equal, hence equal in joint law, to the complex Gaussian family $`(\sqrt2\zeta'(k_d))_{d\in D_{Q'}}`$, and its second moments
satisfy the hypotheses with $`A=A_M`$ by Lemma S3.2. Since every $`z(\omega)`$ is continuous and $`D_{Q'}`$ is dense in $`Q'`$,
$`\sup_{Q'}|z|=\sup_{D_{Q'}}|z|`$ surely. Lemma S3.4(a), (b) on each $`Q'`$, Minkowski, respectively a union bound, give the
claims. (The grids $`D\cap Q_{ij}`$ of the dyadic boxes are used only in part (a).) $`\square`$

*Remark (the paper's windows).* $`[0,1]\times[-2,2]`$ (L538–543, L614–624) and $`[0,4]\times[j,j+1]`$ (L1172–1183) are
unions of $`4`$ unit boxes; so $`\|\sup|z_M|\|_q\le16C_0\sqrt q`$ and $`\mathbb P(\sup|z_M|\ge4eC_0\sqrt\lambda)\le4e^{-\lambda}`$ on
both, for all $`M\ge1`$, which are the supremum and tail bounds of the linear part in the proofs of Lemma 3.3 (L614–624) and
Lemma 3.14 (L1172–1183), for the continuous version constructed here (the paper's proofs of those
steps, given these inputs, are the chaining of Lemma S3.4).

**Lemma S3.7 (structure of the linear object).** Let $`M\gt 0`$, $`W`$ an isonormal pair, $`z:=z_M[W]`$, $`s\gt 0`$.
(a) (Spatial invariance.) For $`a\in\mathbb R`$: $`\mathrm{Law}(\tau_az)=\mathfrak z_M`$.
(b) (Adaptedness.) The restriction $`z|_{[0,s]\times\mathbb R}`$ is $`\mathcal G_{(0,s)}`$-measurable.
(c) (Restart.) Almost surely, for all $`(t,x)\in[0,\infty)\times\mathbb R`$:
```math
z(s+t,x)-\big(S(t)z(s)\big)(x)=z_M[\theta_sW](t,x).
```
$`z_M[\theta_sW]`$ is $`\mathcal G_{(s,\infty)}`$-measurable and has law $`\mathfrak z_M`$.
(d) Hence $`z|_{[0,s]\times\mathbb R}`$ and $`z^{(s)}:=z(s+\cdot)-S(\cdot)z(s)`$ are independent, and $`z^{(s)}\sim\mathfrak z_M`$.

*Proof.* (a) $`\tau_az`$ is a random element of $`\mathcal Z_M`$ with $`\tau_az(t,x)=\sqrt2\zeta(k_{t,x+a})`$ a.s. (Theorem S3.6(b)); it is a
complex Gaussian family with the same two complex covariances as $`z`$ (Lemma S3.2(d)), so its finite-dimensional laws on
$`D`$ are those of $`z`$ (SF2(a)) and SF5 gives the claim. (b) For $`(t,x)\in D`$ with $`t\le s`$, $`z(t,x)=\sqrt2\zeta(k_{t,x})`$ a.s. and
$`k_{t,x}\in H_{(0,s)}`$, so $`z(t,x)`$ is $`\mathcal G_{(0,s)}`$-measurable ($`\mathcal G_{(0,s)}\supseteq\mathcal N`$); every value on
$`[0,s]\times\mathbb R`$ is a limit of such values; SF5. (c) Fix $`(t,x)`$ with $`t\gt 0`$ ($`t=0`$ is trivial). By Lemma S2.3(b),
$`(S(t)z(s))(x)=\int_{-\pi M}^{\pi M}H_t(x,y)z(s,y)\,\mathrm dy`$. Lemma S1.5 with $`E=[-\pi M,\pi M]`$, $`a(y)=H_t(x,y)`$,
$`h_y=\sqrt2k_{s,y}`$ (continuous by Lemma S3.2(e)) and $`Y(y)=z(s,y)`$ gives $`(S(t)z(s))(x)=\sqrt2\zeta(\bar h)`$ a.s., where by
Lemma S2.2(d)
```math
\bar h(r,y')=\mathbf 1_{r\lt s}\mathbf 1_{[-\pi M,\pi M)}(y')\int_{-\pi M}^{\pi M}H_t(x,y)H_{s-r}(y,y')\,\mathrm dy=\mathbf 1_{r\lt s}\mathbf 1_{[-\pi M,\pi M)}(y')H_{t+s-r}(x,y').
```
Hence $`k_{s+t,x}-\bar h=\mathbf 1_{s\lt r\lt s+t}\mathbf 1_{[-\pi M,\pi M)}(y')H_{s+t-r}(x,y')=T_sk_{t,x}`$, and by Lemma S1.2(a),
S1.4(b) and Theorem S3.6(b) for the isonormal pair $`\theta_sW`$:
$`z(s+t,x)-(S(t)z(s))(x)=\sqrt2\zeta(T_sk_{t,x})=\sqrt2\zeta[\theta_sW](k_{t,x})=z_M[\theta_sW](t,x)`$ a.s. Both sides are continuous in
$`(t,x)`$ (Lemma S2.3(a)), so the identity holds a.s. for all $`(t,x)`$. The values $`(\theta_sW)_j(k_d)=W_j(T_sk_d)`$ are
$`\mathcal G_{(s,\infty)}`$-measurable; Theorem S3.6(a), (c). (d) Lemma S1.4(a) with (b), (c). $`\square`$

**Lemma S3.8 (weak form of the linear equation; L528–535).** Let $`M\gt 0`$, $`W`$ an isonormal pair, $`z:=z_M[W]`$. For every
real $`\phi\in C_c^\infty([0,\infty)\times\mathbb R)`$, almost surely
```math
\int_0^\infty\!\!\int_{\mathbb R}z(t,x)\big(-\partial_t\phi-\partial_x^2\phi+\phi\big)(t,x)\,\mathrm dx\,\mathrm dt=\sqrt2\,\zeta_M(P_M\phi),\qquad
P_M\phi(r,y):=\sum_{m\in\mathbb Z}\phi(r,y+2\pi mM).
```
That is, $`(\partial_t+1-\partial_x^2)z=\sqrt2\zeta_M`$ with $`z(0)=0`$ in the sense of distributions on $`[0,\infty)\times\mathbb R`$.

*Proof.* Lemma S1.5 with $`E=\mathrm{supp}\phi`$, $`a=\mathcal L\phi`$ ($`b=1`$ in Lemma S2.8), $`h_{t,x}=\sqrt2k_{t,x}`$, $`Y=z`$, gives
that the left side equals $`\sqrt2\zeta(\bar h)`$ a.s., where, with $`\tau=t-r`$,
```math
\bar h(r,y)=\mathbf 1_{[-\pi M,\pi M)}(y)\sum_m\int_0^\infty\!\!\int_{\mathbb R}q_\tau(x-y+2\pi mM)(\mathcal L\phi)(r+\tau,x)\,\mathrm dx\,\mathrm d\tau
=\mathbf 1_{[-\pi M,\pi M)}(y)\sum_m\phi(r,y-2\pi mM)
```
by Lemma S2.8 at the points $`y-2\pi mM`$ (sum and integral exchanged by Tonelli,
$`\sum_m\iint q|\mathcal L\phi|=\iint H^M|\mathcal L\phi|\lt \infty`$). So $`\bar h=J_MP_M\phi`$ and $`\zeta(\bar h)=\zeta_M(P_M\phi)`$. $`\square`$

**Proposition S3.9 (Fourier modes as Ornstein–Uhlenbeck processes).** Let $`M\gt 0`$, $`W`$ an isonormal pair, $`z:=z_M[W]`$,
and for $`n\in\mathbb Z_M`$, $`t\ge0`$ let $`b_{n,t}(r,y):=\mathbf 1_{0\lt r\lt t}\mathbf 1_{[-\pi M,\pi M)}(y)\overline{e_n(y)}\in H_{\mathbb C}`$.
(a) $`(\zeta(b_{n,t}))_{n,t}`$ is a complex Gaussian family with $`\mathbb E[\zeta(b_{n,t})\overline{\zeta(b_{n',s})}]=2(t\wedge s)\delta_{nn'}`$
and $`\mathbb E[\zeta(b_{n,t})\zeta(b_{n',s})]=0`$. Hence the real processes $`\mathrm{Re}\zeta(b_{n,\cdot})`$,
$`\mathrm{Im}\zeta(b_{n,\cdot})`$, $`n\in\mathbb Z_M`$, are independent, centred, with covariance $`t\wedge s`$. Each
$`t\mapsto\zeta(b_{n,t})`$ has the continuous version
```math
\beta_n:=\mathrm{Ext}^1\big((\zeta(b_{n,d}))_{d\in\mathbb D_{\ge0}}\big),
```
where $`U^1\subseteq\mathbb C^{\mathbb D_{\ge0}}`$ is the Borel set of $`c`$ that are uniformly continuous on $`\mathbb D\cap[0,n]`$ for every
$`n\in\mathbb N`$ and satisfy $`c_0=0`$, and $`\mathrm{Ext}^1(c)`$ is the continuous extension of $`c`$ to $`[0,\infty)`$ for $`c\in U^1`$, and
$`0`$ otherwise (a Borel map into $`C([0,\infty);\mathbb C)`$, as in Definition S3.5). So $`t\mapsto\beta_n(\omega,t)`$ is continuous
with $`\beta_n(\omega,0)=0`$ for **every** $`\omega`$, $`\beta_n(t)`$ is $`\sigma(W)`$-measurable, $`\beta_n(t)=\zeta(b_{n,t})`$ a.s. for each $`t`$, and
$`\mathbb E|\beta_n(t)|^2=2t`$ (a complex Brownian motion). The processes $`\beta_n`$, $`n\in\mathbb Z_M`$, are independent.
(b) Define the Ornstein–Uhlenbeck modes, for every $`\omega`$ and $`t\ge0`$,
```math
z_n(t):=\sqrt2\Big[\beta_n(t)-\lambda_n\int_0^te^{-\lambda_n(t-u)}\beta_n(u)\,\mathrm du\Big]
```
(continuous in $`t`$, $`z_n(0)=0`$). Almost surely, for all $`t\ge0`$ simultaneously, the Fourier coefficients of $`z(t)`$ are
$`\widehat{z(t)}(n)=\int_{-\pi M}^{\pi M}z(t,x)\overline{e_n(x)}\,\mathrm dx=z_n(t)`$. (So $`z_n`$ is everywhere defined, and equals the Fourier
coefficient on a full-measure event; Lemma S8.4 and [R3] use this $`z_n`$.)
(c) For every $`t`$ and $`\omega`$, $`z(t,\cdot)=\sum_n\widehat{z(t)}(n)e_n`$ in $`L^2(-\pi M,\pi M)`$; the processes $`z_n`$, $`n\in\mathbb Z_M`$, are
independent; $`\mathbb E|z_n(t)|^2=2(1-e^{-2\lambda_nt})/\lambda_n\uparrow2/\lambda_n`$, which is $`\mathbb E|g_n|^2/\langle n\rangle^2`$, the
variance of the $`e_n`$-coefficient of $`\mathfrak g_M`$ (L74–76); $`\mathrm{Re}z_n`$, $`\mathrm{Im}z_n`$ have variance
$`(1-e^{-2\lambda_nt})/\lambda_n\to1/\lambda_n`$.

*Proof.* (a) $`\langle b_{n,t},b_{n',s}\rangle=(t\wedge s)\langle\overline{e_n},\overline{e_{n'}}\rangle=(t\wedge s)\delta_{nn'}`$; Lemma S1.2(b); the
real covariances follow as in the proof of Theorem S3.6(b), and mutual independence of the countably many blocks
$`\{\mathrm{Re}\zeta(b_{n,t}),\mathrm{Im}\zeta(b_{n,t}):t\ge0\}`$, $`n\in\mathbb Z_M`$, from the countable-block form of SF2(b);
the $`\beta_n`$ are measurable functions of these blocks. Continuity: for each $`i\in\mathbb N_0`$, $`X(t,x):=\zeta(b_{n,t})`$
(constant in $`x`$) satisfies the hypotheses of Lemma S3.4 on $`[i,i+1]\times[0,1]`$ with $`A=2(i+1)`$, since
$`\mathbb E|X(t)-X(t')|^2=2|t-t'|\le2|t-t'|^{1/2}`$ for $`|t-t'|\le1`$; so a.s. $`(\zeta(b_{n,d}))_d`$ is uniformly continuous on every
$`\mathbb D\cap[0,n]`$, and $`\zeta(b_{n,0})=\zeta(0)=0`$ a.s.; hence $`\mathbb P((\zeta(b_{n,d}))_d\in U^1)=1`$, and $`\beta_n(t)=\zeta(b_{n,t})`$ a.s.
for each $`t`$ by the argument of Theorem S3.6(b). (b) Fix $`t\gt 0`$. Lemma S1.5 with
$`E=[-\pi M,\pi M]`$, $`a=\overline{e_n}`$, $`Y(x)=z(t,x)`$, $`h_x=\sqrt2k_{t,x}`$, and Lemma S2.2(c) (with the symmetry of $`H^M`$) give
$`\widehat{z(t)}(n)=\sqrt2\zeta(\bar h)`$ a.s. with $`\bar h(r,y)=\mathbf 1_{0\lt r\lt t}\mathbf 1_{[-\pi M,\pi M)}(y)e^{-\lambda_n(t-r)}\overline{e_n(y)}`$. In $`H_{\mathbb C}`$,
$`\bar h=b_{n,t}-\lambda_n\int_0^te^{-\lambda_n(t-u)}b_{n,u}\,\mathrm du`$ (pointwise: for $`r\lt t`$,
$`1-\lambda_n\int_r^te^{-\lambda_n(t-u)}\mathrm du=e^{-\lambda_n(t-r)}`$; for $`r\ge t`$ both sides vanish; $`u\mapsto b_{n,u}`$ is continuous,
$`\|b_{n,u}-b_{n,u'}\|^2=|u-u'|`$). Lemma S1.5 with $`E=[0,t]`$, $`a(u)=\lambda_ne^{-\lambda_n(t-u)}`$, $`Y=\beta_n`$ gives
$`\widehat{z(t)}(n)=z_n(t)`$ for fixed $`t`$ a.s.; both sides are continuous in $`t`$. (c) SF1; $`z_n`$ is a measurable function of $`\beta_n`$ by
definition (a Riemann integral of a continuous path); $`\mathbb E|z_n(t)|^2=\mathbb E|\widehat{z(t)}(n)|^2=2\cdot2\|\bar h\|^2=4\int_0^te^{-2\lambda_n(t-r)}\mathrm dr`$. The coefficient of $`e_n`$ in
$`(2\pi M)^{-1/2}\sum g_n\langle n\rangle^{-1}e^{inx}`$ is $`g_n/\langle n\rangle`$, with $`\mathbb E|g_n|^2=2`$. $`\square`$

*Remark.* (b) defines the OU modes by integration by parts against continuous Brownian paths: no stochastic integral
with a random integrand occurs. Independence of the modes holds within one volume; modes of different volumes with
the same index are not independent of each other in any useful way, and identifying them would not be the paper's
synchronous coupling (which is Proposition S6.6).

**Lemma S3.10 (differentiable versions).** Let $`Q=[t_1,t_2]\times[x_1,x_2]`$ and $`\kappa:Q\to H_{\mathbb C}`$ such that the
$`H_{\mathbb C}`$-valued partial derivatives $`\partial_t\kappa`$, $`\partial_x\kappa`$, $`\partial_x\partial_t\kappa`$ exist on $`Q`$ (one-sided at the
boundary), and $`\kappa,\partial_t\kappa,\partial_x\kappa,\partial_x\partial_t\kappa`$ are Lipschitz continuous on $`Q`$ for the distance
$`|t-s|+|x-y|`$. Let $`W`$ be an isonormal
pair. Then there are versions $`Y,Y_t,Y_x,Y_{tx}`$ of $`\sqrt2\zeta(\kappa)`$, $`\sqrt2\zeta(\partial_t\kappa)`$, $`\sqrt2\zeta(\partial_x\kappa)`$,
$`\sqrt2\zeta(\partial_x\partial_t\kappa)`$, continuous on $`Q`$ for every $`\omega`$, such that almost surely $`Y\in C^1(Q)`$,
$`\partial_tY=Y_t`$, $`\partial_xY=Y_x`$, and $`\partial_xY_t=Y_{tx}`$. Consequently, for $`a,b\in\{0,1\}`$,
$`\mathbb E|\partial_t^a\partial_x^bY(t,x)|^2=4\|\partial_t^a\partial_x^b\kappa(t,x)\|^2`$ and
$`\mathbb E\iint_Q|\partial_t^a\partial_x^bY|^2=4\iint_Q\|\partial_t^a\partial_x^b\kappa\|^2`$ (with $`\partial_t\partial_x Y:=\partial_x\partial_tY`$).

*Proof.* Extend each of the four maps to $`[0,\infty)\times\mathbb R`$ by composing with the coordinatewise clamping onto $`Q`$,
which is $`1`$-Lipschitz for the distance $`|t-s|+|x-y|`$. For a map $`\kappa'`$ with Lipschitz constant $`\ell`$ for that distance,
$`\mathbb E|\sqrt2\zeta(\kappa'(t,x))-\sqrt2\zeta(\kappa'(s,y))|^2=4\|\kappa'(t,x)-\kappa'(s,y)\|^2\le4\ell^2(|t-s|+|x-y|)^2`$, which on a unit
box (where $`|t-s|,|x-y|\le1`$) is at most $`8\ell^2(|t-s|^{1/2}+|x-y|)`$; with $`\mathbb E|\sqrt2\zeta(\kappa'(t_0,x_0))|^2=4\|\kappa'(t_0,x_0)\|^2`$ at the corner,
the hypotheses of Lemma S3.4 hold with $`A:=\max(8\ell^2,4\sup\|\kappa'\|^2)`$; Lemma S3.4 and the extension procedure of
Theorem S3.6(a) give continuous versions. For fixed $`(t,x)\in Q`$, Lemma S1.5 with $`E=[t_1,t]`$ and SF7 (fundamental
theorem of calculus in $`H_{\mathbb C}`$) give $`\int_{t_1}^tY_t(s,x)\,\mathrm ds=\sqrt2\zeta(\kappa(t,x)-\kappa(t_1,x))=Y(t,x)-Y(t_1,x)`$ a.s.;
both sides are continuous in $`(t,x)`$, so a.s. the identity holds on all of $`Q`$, and $`\partial_tY=Y_t`$. In the same way
$`Y(t,x)-Y(t,x_1)=\int_{x_1}^xY_x(t,y)\mathrm dy`$ and $`Y_t(t,x)-Y_t(t,x_1)=\int_{x_1}^xY_{tx}(t,y)\mathrm dy`$ hold a.s. on $`Q`$. The
moment identities follow from Lemma S1.2(b) and Tonelli. $`\square`$

---

## 4. The random PDE for the remainder

**Lemma S4.1 (the nonlinearity).** Let $`p\gt 1`$ and $`a,b,v,z\in\mathbb C`$.
(a) $`F\in C^1(\mathbb R^2;\mathbb R^2)`$, $`|F(a)|=|a|^p`$, $`\|DF(a)\|\le p|a|^{p-1}`$; $`F`$ is uniformly continuous on bounded sets.
(b) $`|F(a)-F(b)|\le p\max(|a|,|b|)^{p-1}|a-b|`$.
(c) $`|F(a)-F(b)|\le|a|^p+|b|^p\le(|a|+|b|)^p`$.
(d) (Monotonicity.) $`\mathrm{Re}\big((F(a)-F(b))\overline{(a-b)}\big)\ge(|a|^p-|b|^p)(|a|-|b|)\ge0`$.
(e) (Dissipativity.) $`-2\mathrm{Re}\big(\bar vF(v+z)\big)\le-2^{-p}|v|^{p+1}+2^{p+1}|z|^{p+1}`$.
(f) If $`f\in X`$ then $`F\circ f\in X`$; if $`G\in C([0,T];X)`$ then $`F\circ G\in C([0,T];X)`$; periodicity is preserved.

*Proof.* (a) Off $`0`$, $`F`$ is smooth with $`DF(a)h=|a|^{p-1}h+(p-1)|a|^{p-3}\mathrm{Re}(\bar ah)\,a`$, so
$`\|DF(a)\|\le p|a|^{p-1}`$; at $`0`$, $`|F(h)|=|h|^p=o(|h|)`$ since $`p\gt 1`$, so $`DF(0)=0`$, and $`DF(a)\to0`$ as $`a\to0`$. (b) Mean value
inequality (SF12) on the segment $`[a,b]`$, on which $`|\cdot|\le\max(|a|,|b|)`$. (c) Superadditivity of $`s\mapsto s^p`$ on
$`[0,\infty)`$. (d) $`\mathrm{Re}(F(a)\bar a)=|a|^{p+1}`$ and $`\mathrm{Re}(F(a)\bar b)\le|a|^p|b|`$, so the left side is at least
$`|a|^{p+1}+|b|^{p+1}-|a|^p|b|-|b|^p|a|=(|a|^p-|b|^p)(|a|-|b|)`$. (e) With $`w:=v+z`$:
$`-2\mathrm{Re}(\bar vF(w))=-2|w|^{p+1}+2\mathrm{Re}(\bar zF(w))\le-2|w|^{p+1}+2|z||w|^p`$. Young's inequality with exponents
$`\frac{p+1}p,p+1`$ gives $`2|z||w|^p\le|w|^{p+1}+\varkappa_p|z|^{p+1}`$ with $`\varkappa_p=\frac{2^{p+1}}{p+1}\big(\frac p{p+1}\big)^p\le2^p`$. By
convexity, $`|v|^{p+1}\le2^p(|w|^{p+1}+|z|^{p+1})`$, i.e. $`-|w|^{p+1}\le-2^{-p}|v|^{p+1}+|z|^{p+1}`$. Altogether the left side is at
most $`-2^{-p}|v|^{p+1}+(1+2^p)|z|^{p+1}`$. (f) By (a). $`\square`$

**Definition S4.2 (mild solution).** Let $`T\gt 0`$, $`\varphi\in X`$, $`z\in C([0,T];X)`$. A *mild solution on* $`[0,T]`$ of
```math
\partial_tv=\partial_x^2v-v-F(v+z),\qquad v(0)=\varphi,\tag{4.1}
```
is $`v\in C([0,T];X)`$ with $`v=S(\cdot)\varphi-\mathcal D_1[F\circ(v+z)]`$ on $`[0,T]`$. For $`z\in C([0,\infty);X)`$ a mild solution on
$`[0,\infty)`$ is a $`v\in C([0,\infty);X)`$ that is a mild solution on every $`[0,T]`$. (For $`\beta=0`$, (4.1) with $`z=z_L`$ is the
paper's equation (eq-pointwise-p1) for the remainder $`\varphi_L`$, L552–558.)

**Proposition S4.3 (local existence; uniqueness).** Let $`\varrho,\varrho_z\ge0`$, $`\varrho_*:=\varrho+1`$ and
$`\tau_0(\varrho,\varrho_z):=\min\{1,(\varrho_*+\varrho_z)^{-p},(2p(\varrho_*+\varrho_z)^{p-1})^{-1}\}`$. If $`\|\varphi\|\le\varrho`$, $`\|z\|_T\le\varrho_z`$ and
$`\tau:=\min(T,\tau_0)`$, then (4.1) has exactly one mild solution on $`[0,\tau]`$ with $`\|v\|_\tau\le \varrho_*`$. Moreover, two mild
solutions on $`[0,T']`$, $`T'\le T`$, coincide.

*Proof.* $`\Phi(v):=S(\cdot)\varphi-\mathcal D_1[F\circ(v+z)]`$ maps $`C([0,\tau];X)`$ into itself (Lemmas S2.3, S2.4, S4.1(f)). For
$`\|v\|_\tau,\|w\|_\tau\le \varrho_*`$, Lemmas S2.3(a), S2.4(a) and S4.1(b) give $`\|\Phi(v)\|_\tau\le\varrho+\tau(\varrho_*+\varrho_z)^p\le \varrho_*`$ and
$`\|\Phi(v)-\Phi(w)\|_\tau\le\tau p(\varrho_*+\varrho_z)^{p-1}\|v-w\|_\tau\le\frac12\|v-w\|_\tau`$; SF10. For uniqueness, if $`v,w`$ are mild
solutions on $`[0,T']`$ then $`e(t):=\|v(t)-w(t)\|`$ is continuous and $`e(t)\le\Lambda\int_0^te`$ with
$`\Lambda:=p(\|v\|_{T'}+\|w\|_{T'}+\|z\|_T)^{p-1}`$; SF9 gives $`e=0`$. $`\square`$

**Lemma S4.4 (a priori bound).** If $`v`$ is a mild solution of (4.1) on $`[0,T]`$, then for all $`(t,x)\in[0,T]\times\mathbb R`$
```math
|v(t,x)|^2\le\big[S_2(t)|\varphi|^2\big](x)+2^{p+1}\big[\mathcal D_2(|z|^{p+1})\big](t,x),\qquad\text{hence}\qquad
\|v(t)\|^2\le\|\varphi\|^2+2^p\|z\|_t^{p+1}.
```

*Proof.* Lemma S2.7 with $`a=1`$, $`r_0=\varphi`$, $`G=-F\circ(v+z)`$ gives
$`|v|^2\le S_2(t)|\varphi|^2+\mathcal D_2(-2\mathrm{Re}(\bar vF(v+z)))`$; by Lemma S4.1(e) and Lemma S2.4(b) the second term is at most
$`\mathcal D_2(2^{p+1}|z|^{p+1})`$. Then $`\|S_2(t)|\varphi|^2\|\le e^{-2t}\|\varphi\|^2`$ and $`2^{p+1}\int_0^te^{-2(t-s)}\mathrm ds\le2^p`$. $`\square`$

**Theorem S4.5 (global well-posedness; solution maps).**
(a) For every $`\varphi\in X`$ and $`z\in C([0,\infty);X)`$, (4.1) has a unique mild solution $`v=v[\varphi,z]`$ on $`[0,\infty)`$, and
$`\|v(t)\|^2\le\|\varphi\|^2+2^p\|z\|_t^{p+1}`$. The same holds on $`[0,T]`$ for $`z\in C([0,T];X)`$.
(b) (Lipschitz dependence.) Let $`T\gt 0`$, $`\|\varphi\|,\|\varphi'\|\le\varrho`$, $`\|z\|_T,\|z'\|_T\le\varrho_z`$,
$`\varrho_*:=(\varrho^2+2^p\varrho_z^{p+1})^{1/2}+\varrho_z`$ and $`\Lambda:=p\varrho_*^{p-1}`$. Then
$`\|v[\varphi,z]-v[\varphi',z']\|_T\le(\|\varphi-\varphi'\|+\Lambda T\|z-z'\|_T)\,e^{\Lambda T}`$.
(c) (Causality.) $`v[\varphi,z]|_{[0,T]}`$ depends only on $`\varphi`$ and $`z|_{[0,T]}`$.
(d) (Equivariance, periodicity.) $`\tau_av[\varphi,z]=v[\tau_a\varphi,\tau_az]`$; if $`\varphi\in C_{{\rm per},M}`$ and $`z(t)\in C_{{\rm per},M}`$
for all $`t`$, then $`v(t)\in C_{{\rm per},M}`$ for all $`t`$.
(e) (Cocycle.) $`v[\varphi,z](s+\cdot)=v\big[v[\varphi,z](s),z(s+\cdot)\big]`$ for every $`s\ge0`$.
(f) (The solution map of the stochastic equation.) For $`M\gt 0`$ let $`\mathcal P_M`$ be the Polish space of continuous
$`\psi:[0,\infty)\times\mathbb R\to\mathbb C`$ that are $`2\pi M`$-periodic in $`x`$ (compact-open topology), and
```math
\Psi_M:C_{{\rm per},M}\times \mathcal Z_M\to\mathcal P_M,\qquad\Psi_M(\varphi,z):=v[\varphi,z]+z .
```
$`\Psi_M`$ is continuous, $`\Psi_M(\varphi,z)(0)=\varphi`$, $`\tau_a\Psi_M(\varphi,z)=\Psi_M(\tau_a\varphi,\tau_az)`$, $`\Psi_M(\varphi,z)|_{[0,T]}`$
depends only on $`(\varphi,z|_{[0,T]})`$, $`\psi=\Psi_M(\varphi,z)`$ satisfies $`\psi(t)=S(t)\varphi+z(t)-\mathcal D_1[F\circ\psi](t)`$, and for every
$`s\ge0`$
```math
\Psi_M(\varphi,z)(s+\cdot)=\Psi_M\big(\Psi_M(\varphi,z)(s),\,z^{(s)}\big),\qquad z^{(s)}(t):=z(s+t)-S(t)z(s),\tag{4.2}
```
where $`z\mapsto z^{(s)}`$ is a continuous map $`\mathcal Z_M\to \mathcal Z_M`$. Moreover, for $`\psi\in\mathcal P_M`$ and $`t\gt 0`$ the Duhamel
integrand $`(s,x)\mapsto(S(t-s)F(\psi(s)))(x)`$ is continuous on $`[0,t]\times\mathbb R`$, in particular Borel on $`[0,t)\times\mathbb R`$, and
$`\mathcal D_1[F\circ\psi](t,x)=\int_0^t(S(t-s)F(\psi(s)))(x)\,\mathrm ds`$ (the pointwise form used in Part II, [R5](ii)).

*Proof.* (a) Fix $`T`$, put $`\varrho_z:=\|z\|_T`$, $`\varrho:=(\|\varphi\|^2+2^p\varrho_z^{p+1})^{1/2}`$, $`\tau:=\tau_0(\varrho,\varrho_z)`$. Suppose $`v`$ is a
mild solution on $`[0,k\tau\wedge T]`$ ($`k=0`$: $`v(0)=\varphi`$). By Lemma S4.4, $`\|v(k\tau\wedge T)\|\le\varrho`$. Proposition S4.3 with
datum $`v(k\tau)`$ and forcing $`z(k\tau+\cdot)`$ gives a mild solution $`w`$ on $`[0,\tau\wedge(T-k\tau)]`$; set $`v(k\tau+t):=w(t)`$. By the
splitting in Lemma S2.4(a), for $`t=k\tau+t'`$: $`S(t)\varphi-\mathcal D_1[F\circ(v+z)](t)=S(t')v(k\tau)-\mathcal D_1[F\circ(w+z(k\tau+\cdot))](t')=w(t')`$, so
the glued function is a mild solution on $`[0,(k+1)\tau\wedge T]`$. After finitely many steps we reach $`T`$; uniqueness
(Proposition S4.3) makes the solutions for different $`T`$ consistent; the bound is Lemma S4.4. (b) By (a) and
$`\|z\|\le\varrho_z`$, $`|v+z|,|v'+z'|\le \varrho_*`$ pointwise on $`[0,T]\times\mathbb R`$, so Lemma S4.1(b) gives
$`e(t):=\|v(t)-v'(t)\|\le\|\varphi-\varphi'\|+\Lambda\int_0^t(e+\|z-z'\|)`$; SF9. (c) The restriction to $`[0,T]`$ is the unique mild
solution on $`[0,T]`$. (d) $`\tau_a`$ commutes with $`S`$, $`\mathcal D_1`$ (Lemma S2.4(c)) and with $`F\circ`$; uniqueness. Periodicity:
$`a=2\pi M`$. (e) Lemma S2.4(a) gives $`v(s+t)=S(t)v(s)-\mathcal D_1[F\circ(v(s+\cdot)+z(s+\cdot))](t)`$; uniqueness. (f) For $`z\in \mathcal Z_M`$,
$`t\mapsto z(t)\in C([0,\infty);C_{{\rm per},M})`$, and the topologies of $`\mathcal Z_M`$, $`\mathcal P_M`$ are those of uniform convergence on
$`[0,T]\times\mathbb R`$ for all $`T`$; continuity follows from (b), periodicity from (d), causality from (c). With $`v:=v[\varphi,z]`$,
$`\psi:=v+z`$ and $`\tilde v(t):=\psi(s+t)-z^{(s)}(t)=v(s+t)+S(t)z(s)`$, (e) gives
$`\tilde v(t)=S(t)(v(s)+z(s))-\mathcal D_1[F\circ(\tilde v+z^{(s)})](t)`$, i.e. $`\tilde v=v[\psi(s),z^{(s)}]`$, which is (4.2). The map
$`z\mapsto z^{(s)}`$ is continuous with $`z^{(s)}(0)=0`$ and $`z^{(s)}`$ periodic and continuous (Lemma S2.3(a), (b)). For the
Duhamel integrand: $`s\mapsto F\circ\psi(s)\in X`$ is continuous (Lemma S4.1(f)), $`(\tau,f)\mapsto S(\tau)f`$ is jointly continuous
$`[0,\infty)\times X\to X`$ (Lemma S2.3(a)), and $`(f,x)\mapsto f(x)`$ is continuous $`X\times\mathbb R\to\mathbb C`$; the pointwise form is
Lemma S2.4. $`\square`$

**Lemma S4.6 (stability under perturbations; an optional tool, not used elsewhere in Parts I–II).** Let $`T\gt 0`$, $`\varphi,\tilde\varphi\in X`$,
$`z,\tilde z,e\in C([0,T];X)`$, $`v:=v[\varphi,z]`$, and let $`\tilde v\in C([0,T];X)`$ satisfy
$`\tilde v=S(\cdot)\tilde\varphi-\mathcal D_1[F\circ(\tilde v+\tilde z)]+e`$ on $`[0,T]`$. Put $`\varrho_*:=\sup_{t\le T}(\|v(t)\|+\|z(t)\|)+2`$,
$`\Lambda:=p\varrho_*^{p-1}`$, and assume $`\|z-\tilde z\|_T\le1`$ and
$`\delta:=\|\varphi-\tilde\varphi\|+\|e\|_T+\Lambda T\|z-\tilde z\|_T`$ satisfies $`\delta e^{\Lambda T}\lt 1`$. Then
$`\|\tilde v-v\|_T\le\delta e^{\Lambda T}`$.

*Proof.* $`E(t):=\|\tilde v(t)-v(t)\|`$ is continuous and $`E(0)\le\delta\lt 1`$. Let $`\tau^*:=\sup\{\tau\le T:E\le1\text{ on }[0,\tau]\}\gt 0`$.
On $`[0,\tau^*]`$, $`|\tilde v+\tilde z|,|v+z|\le \varrho_*`$, so $`E(t)\le\delta+\Lambda\int_0^tE`$ and $`E\le\delta e^{\Lambda t}\lt 1`$ (SF9). If
$`\tau^*\lt T`$, continuity would give $`E\le1`$ beyond $`\tau^*`$. So $`\tau^*=T`$. $`\square`$

**Lemma S4.7 (weak formulation).** Let $`b\in\mathbb R`$, $`T\gt 0`$, $`\varphi\in X`$, $`G\in C([0,T];X)`$, $`v:=S_b(\cdot)\varphi+\mathcal D_bG`$. For
every $`\phi\in C_c^\infty([0,T)\times\mathbb R;\mathbb C)`$:
$`\int_0^T\!\!\int v(-\partial_t\phi-\partial_x^2\phi+b\phi)=\int\varphi\,\phi(0,\cdot)+\int_0^T\!\!\int G\phi`$.

*Proof.* $`v_\varepsilon:=\rho_\varepsilon*v`$ is classical with $`\partial_tv_\varepsilon=\partial_x^2v_\varepsilon-bv_\varepsilon+\rho_\varepsilon*G`$ (Lemmas S2.4(c), (e),
S2.5); multiply by $`\phi`$, integrate by parts once in $`t`$ and twice in $`x`$ (compact support), and let $`\varepsilon\to0`$ using the
uniform convergences of Lemma S2.4(e). $`\square`$

---

## 5. The local barrier: the pointwise estimate for $`\beta=0`$

The paper (L560–576) computes $`(\partial_t-\Delta)\chi_L`$ for $`\chi_L=|\varphi_L|^2`$ classically, derives (eq-pointwise-p2) and
applies [MW20a, Thm 4.2]. The classical computation needs $`\varphi_L\in C^{1,2}`$, which holds for $`t\gt 0`$ by interior
parabolic Schauder estimates (the forcing $`F(\psi_L)`$ is locally Hölder) but is not stated; the cited theorem's
hypotheses are not reproduced. We replace both steps: the inequality is proved for the spatial mollification of the
remainder up to an error that vanishes uniformly, and the maximum-principle bound is proved with an explicit barrier.
This is a different route (Deviation 20; §B.1): Corollary S5.3 supplies the conclusion (eq-pointwise) of
Lemma 3.2 at $`\beta=0`$; the intermediate steps of the paper's proof, the classical inequality (eq-pointwise-p2) and
the maximum-principle step with [MW20a, Thm 4.2], are not proved in their printed form.

**Lemma S5.1 (local barrier).** Let $`\kappa\gt 1`$, $`c\gt 0`$, $`A\ge0`$, and let $`\chi:[0,1]\times[-2,2]\to[0,\infty)`$ be continuous
such that on $`(0,1]\times(-2,2)`$: $`\chi(t,\cdot)\in C^2`$, $`\partial_t\chi`$ exists, and
```math
\partial_t\chi-\partial_x^2\chi\le-c\chi^\kappa+A .
```
Let $`\alpha:=(\kappa-1)^{-1}`$, $`d_\alpha:=48\alpha+64\alpha^2`$ and $`B_1:=(2d_\alpha/c)^\alpha`$. Then for all
$`(t,x)\in[\frac12,1]\times[-1,1]`$:
```math
\chi(t,x)\le B_1(2^\alpha+1)+(A/c)^{1/\kappa}+1 .
```

*Proof.* On $`(0,1]\times(-2,2)`$ let $`a(t):=t^{-\alpha}`$, $`b(x):=(4-x^2)^{-2\alpha}`$, $`B_0:=(A/c)^{1/\kappa}+1`$ and
$`B:=B_1(a+b)+B_0`$. Since $`\alpha\kappa=\alpha+1`$: $`a'=-\alpha t^{-\alpha-1}=-\alpha a^\kappa`$. With $`y:=4-x^2\in(0,4]`$:
$`b'=4\alpha xy^{-2\alpha-1}`$ and $`b''=4\alpha y^{-2\alpha-1}+8\alpha(2\alpha+1)x^2y^{-2\alpha-2}\in[0,d_\alpha y^{-2\alpha-2}]`$
(use $`y\le4`$, $`x^2\le4`$), and $`y^{-2\alpha-2}=b^\kappa`$. Hence $`\partial_tB-\partial_x^2B\ge-B_1\alpha a^\kappa-B_1 d_\alpha b^\kappa`$. By
superadditivity of $`s\mapsto s^\kappa`$, $`cB^\kappa\ge cB_1^\kappa a^\kappa+cB_1^\kappa b^\kappa+cB_0^\kappa`$, and $`cB_0^\kappa\ge A+c\gt A`$,
$`cB_1^\kappa=B_1\cdot cB_1^{\kappa-1}=2d_\alpha B_1\ge2\alpha B_1`$. Therefore
```math
-cB^\kappa+A<-2B_1\alpha a^\kappa-2B_1 d_\alpha b^\kappa\le\partial_tB-\partial_x^2B\qquad\text{on }(0,1]\times(-2,2).
```
Choose $`\delta\in(0,\frac12)`$ with $`B_1\delta^{-\alpha}\gt \max\chi`$ and $`B_1(4-(2-\delta)^2)^{-2\alpha}\gt \max\chi`$; then
$`\chi\lt B`$ wherever $`t\le\delta`$ or $`|x|\ge2-\delta`$. Suppose $`\chi\ge B`$ somewhere in $`(0,1]\times(-2,2)`$. The set of such points is a
nonempty compact subset of $`[\delta,1]\times[-2+\delta,2-\delta]`$; let $`t_0`$ be its smallest time coordinate and $`(t_0,x_0)`$ a point
of it. Then $`\chi\lt B`$ on $`(0,t_0)\times(-2,2)`$, so $`\chi(t_0,\cdot)\le B(t_0,\cdot)`$ by continuity, and $`(\chi-B)(t_0,x_0)=0`$ is a maximum
of $`(\chi-B)(t_0,\cdot)`$ at the interior point $`x_0`$: $`\partial_x^2(\chi-B)(t_0,x_0)\le0`$; and $`\partial_t(\chi-B)(t_0,x_0)\ge0`$ (left
difference quotients are positive). Hence at $`(t_0,x_0)`$:
$`\partial_tB-\partial_x^2B\le\partial_t\chi-\partial_x^2\chi\le-c\chi^\kappa+A=-cB^\kappa+A\lt \partial_tB-\partial_x^2B`$, a contradiction. So $`\chi\lt B`$ on
$`(0,1]\times(-2,2)`$, and on $`[\frac12,1]\times[-1,1]`$: $`a\le2^\alpha`$, $`b\le3^{-2\alpha}\le1`$. $`\square`$

**Proposition S5.2 (interior bound for the remainder).** Let $`p\gt 1`$, $`\alpha_p:=\frac2{p-1}`$,
$`B_{1,p}:=(2^{p+1}d_{\alpha_p})^{\alpha_p}`$ and $`C_p:=\max\{4,(B_{1,p}(2^{\alpha_p}+1)+1)^{1/2}\}`$. For every $`\varphi\in X`$ and every
$`z\in C([0,1];X)`$, the mild solution $`v=v[\varphi,z]`$ of (4.1) on $`[0,1]`$ satisfies
```math
\sup_{[\frac12,1]\times[-1,1]}|v|\le C_p\Big(1+\sup_{[0,1]\times[-2,2]}|z|\Big).
```
$`C_p`$ depends only on $`p`$: not on $`\varphi`$, on $`z`$ outside $`[0,1]\times[-2,2]`$, or on any period.

*Proof.* Let $`M_0:=\sup_{[0,1]\times[-2,2]}|z|`$, $`G:=F\circ(v+z)\in C([0,1];X)`$, and for $`\varepsilon\gt 0`$ let
$`v_\varepsilon:=\rho_\varepsilon*v=S(\cdot)(\rho_\varepsilon*\varphi)-\mathcal D_1(\rho_\varepsilon*G)`$ (Lemma S2.4(c)). By Lemmas S2.4(e) and S2.5, $`v_\varepsilon`$ is
classical, $`\partial_tv_\varepsilon=\partial_x^2v_\varepsilon-v_\varepsilon-\rho_\varepsilon*G`$, so $`\chi_\varepsilon:=|v_\varepsilon|^2`$ is $`C^1`$ in $`t`$ and $`C^2`$ in $`x`$ with
```math
\partial_t\chi_\varepsilon-\partial_x^2\chi_\varepsilon=-2|\partial_xv_\varepsilon|^2-2|v_\varepsilon|^2-2\mathrm{Re}\big(\bar v_\varepsilon\,\rho_\varepsilon*G\big)
\le-2\mathrm{Re}\big(\bar v_\varepsilon F(v_\varepsilon+z)\big)+\eta_\varepsilon,
```
where $`\eta_\varepsilon:=2\|v\|_1\sup_{[0,1]\times\mathbb R}|F(v_\varepsilon+z)-\rho_\varepsilon*F(v+z)|`$ (note $`\|v_\varepsilon\|_1\le\|v\|_1`$). As $`\varepsilon\to0`$,
$`v_\varepsilon\to v`$ and $`\rho_\varepsilon*G\to G`$ uniformly (Lemma S2.4(e)), and $`F`$ is uniformly continuous on the ball of radius
$`\|v\|_1+\|z\|_1`$; hence $`\eta_\varepsilon\to0`$. On $`[0,1]\times[-2,2]`$, Lemma S4.1(e) gives
```math
\partial_t\chi_\varepsilon-\partial_x^2\chi_\varepsilon\le-2^{-p}\chi_\varepsilon^{(p+1)/2}+2^{p+1}M_0^{p+1}+\eta_\varepsilon .
```
Lemma S5.1 with $`\kappa=\frac{p+1}2`$ (so $`\alpha=\alpha_p`$), $`c=2^{-p}`$ (so $`B_1=B_{1,p}`$) and $`A=2^{p+1}M_0^{p+1}+\eta_\varepsilon`$ gives on
$`[\frac12,1]\times[-1,1]`$: $`|v_\varepsilon|^2\le B_{1,p}(2^{\alpha_p}+1)+1+\big(2^p(2^{p+1}M_0^{p+1}+\eta_\varepsilon)\big)^{2/(p+1)}`$. Letting $`\varepsilon\to0`$
and using $`(2^{2p+1})^{2/(p+1)}\le16`$: $`|v|^2\le B_{1,p}(2^{\alpha_p}+1)+1+16M_0^2`$, so $`|v|\le C_p+4M_0\le C_p(1+M_0)`$. $`\square`$

**Corollary S5.3 (Lemma 3.2, `measure:lem-pointwise`, for $`\beta=0`$; L538–543).** For every $`M\gt 0`$, $`\varphi\in C_{{\rm per},M}`$ and
$`z\in \mathcal Z_M`$:
```math
\big\|\Psi_M(\varphi,z)\big\|_{L^\infty([\frac12,1]\times[-1,1])}\le(C_p+1)\Big(1+\|z\|_{L^\infty([0,1]\times[-2,2])}\Big).
```
In particular, with $`z=z_M(\omega)`$, (eq-pointwise) holds for $`\beta=0`$ with $`C_{0,p}:=C_p+1`$, for every $`\omega`$, every initial
datum (deterministic or random) and every $`M\gt 0`$ (the paper needs $`M\ge10`$).

*Proof.* $`\Psi_M(\varphi,z)=v+z`$ with $`v=v[\varphi,z]`$; Proposition S5.2 and $`|z|\le\|z\|_{L^\infty([0,1]\times[-2,2])}`$ on
$`[\frac12,1]\times[-1,1]`$. $`\square`$

*Remarks.* (1) Only $`C^1`$ and growth properties of $`F`$ enter (Lemma S4.1(e) needs no derivative at all), so the
argument is valid for every real $`p\gt 1`$. (2) For the tilted equation ($`\beta\gt 0`$, coefficient
$`a(x)=1-\beta(p+1)\mathbf 1_{[-1,1]}(x)\in[1-\beta(p+1),1]`$), Lemma S4.1(e) still gives
$`-2a\mathrm{Re}(\bar vF(v+z))\le-(1-\beta(p+1))2^{-p}|v|^{p+1}+2^{p+1}|z|^{p+1}`$, but the forcing $`a(x)F(v+z)`$ is discontinuous in $`x`$, so the
uniform convergence $`\eta_\varepsilon\to0`$ fails; a smooth cutoff would restore it. This case is not needed: the formalization proves
Proposition 3.1 without the tilted dynamics (Deviation 14).

---

## 6. The solution map: measurability, Markov property, stationarity, synchronous coupling

**Definition S6.1 (stochastic setting; the solution of (eq-psiL) with $`\beta=0`$).** Let $`(\Omega,\mathcal F,\mathbb P)`$ carry an
isonormal pair $`W`$ and let $`M\gt 0`$, $`z_M:=z_M[W]`$ (Definition S3.5). Let $`\Phi:\Omega\to C_{{\rm per},M}`$ be a random initial
datum with $`\sigma(\Phi)\perp\sigma(W)`$. *The solution of (eq-psiL) with $`\beta=0`$, datum $`\Phi`$ and noise* $`\zeta_M`$ is
```math
\psi:=\Psi_M(\Phi,z_M):\Omega\to\mathcal P_M .
```
The past $`\sigma`$-algebras are $`\mathcal F_s:=\sigma(\Phi)\vee\mathcal G_{(0,s)}`$ for $`s\gt 0`$ and $`\mathcal F_0:=\sigma(\Phi)\vee\mathcal N`$. (Such a
space exists for every law of $`\Phi`$: the product of a space carrying $`W`$ with $`(C_{{\rm per},M},\mathrm{Law}(\Phi))`$, SF3.
A datum with $`\mathbb P(\Phi\in C_{{\rm per},M})=1`$, e.g. $`\Phi\sim\mu_M`$, is redefined as $`0`$ on the exceptional null set, which
changes neither its law nor the independence.)

**Lemma S6.2 (measurability, adaptedness, restart, equivariance, equation).** In the setting of Definition S6.1:
(a) $`(\varphi,\omega)\mapsto\Psi_M(\varphi,z_M(\omega))`$ is $`\mathcal B(C_{{\rm per},M})\otimes\sigma(W)`$-measurable, and $`\psi`$ is
$`\sigma(\Phi)\vee\sigma(W)`$-measurable.
(b) For $`s\gt 0`$, $`\psi|_{[0,s]\times\mathbb R}`$ and $`\psi(s)`$ are $`\mathcal F_s`$-measurable.
(c) (Restart.) For $`s\ge0`$, almost surely $`\psi(s+\cdot)=\Psi_M\big(\psi(s),z_M[\theta_sW]\big)`$.
(d) (Equivariance.) $`\tau_a\psi=\Psi_M(\tau_a\Phi,\tau_az_M)`$ for every $`a\in\mathbb R`$ and $`\omega`$.
(e) (Equation.) For every $`\omega`$ and $`t\ge0`$, $`\psi(t)=S(t)\Phi+z_M(t)-\mathcal D_1[F\circ\psi](t)`$ (the mild form of (eq-psiL),
L518–526, with $`\psi-z_M`$ the remainder of L552–558); and for every real $`\phi\in C_c^\infty([0,\infty)\times\mathbb R)`$, almost surely
```math
\iint\psi\,(-\partial_t\phi-\partial_x^2\phi+\phi)=\int\Phi\,\phi(0,\cdot)-\iint F(\psi)\,\phi+\sqrt2\,\zeta_M(P_M\phi).
```
The exceptional null set depends on $`\phi`$ (it comes from Lemma S3.8); the statement is "for each $`\phi`$, almost surely",
not "almost surely, for all $`\phi`$". No use in the formalization needs more.

*Proof.* (a) $`\Psi_M`$ is continuous (Theorem S4.5(f)), $`z_M`$ is $`\sigma(W)`$-measurable (Theorem S3.6(a)), and Borel sets of
products of Polish spaces form the product $`\sigma`$-algebra (SF5). (b) Let $`\iota_s`$ map a continuous periodic field $`y`$ on
$`[0,s]\times\mathbb R`$ to $`y(\cdot\wedge s,\cdot)`$, a continuous map into the periodic fields on $`[0,\infty)\times\mathbb R`$ (it lands in $`\mathcal Z_M`$
when $`y(0,\cdot)=0`$). By causality (Theorem S4.5(c)), $`\psi|_{[0,s]\times\mathbb R}=\Psi_M(\Phi,\iota_s(z_M|_{[0,s]\times\mathbb R}))|_{[0,s]\times\mathbb R}`$, a
continuous function of $`(\Phi,z_M|_{[0,s]\times\mathbb R})`$; and $`z_M|_{[0,s]\times\mathbb R}`$ is $`\mathcal G_{(0,s)}`$-measurable (Lemma S3.7(b)). (c) By
(4.2), $`\psi(s+\cdot)=\Psi_M(\psi(s),z_M^{(s)})`$ for every $`\omega`$, and $`z_M^{(s)}=z_M[\theta_sW]`$ a.s. (Lemma S3.7(c)). (d) Theorem
S4.5(f). (e) Theorem S4.5(f); Lemma S4.7 with $`b=1`$, $`G=-F\circ\psi`$ for the remainder, plus Lemma S3.8. $`\square`$

**Proposition S6.3 (Markov property; kernels).** Let $`M\gt 0`$. For $`t\ge0`$, $`\varphi\in C(\mathbb R;\mathbb C)`$ and Borel
$`B\subseteq C(\mathbb R;\mathbb C)`$ define
```math
P^M_t(\varphi,B):=\mathfrak z_M\big(\{z\in \mathcal Z_M:\Psi_M(\varphi,z)(t)\in B\}\big)\quad(\varphi\in C_{{\rm per},M}),\qquad P^M_t(\varphi,\cdot):=\delta_\varphi\quad(\varphi\notin C_{{\rm per},M}).
```
(a) $`P^M_t`$ is a Markov kernel on $`C(\mathbb R;\mathbb C)`$, $`P^M_0(\varphi,\cdot)=\delta_\varphi`$, $`P^M_t(\varphi,C_{{\rm per},M})=1`$ for
$`\varphi\in C_{{\rm per},M}`$, and for bounded continuous $`f`$ the map $`\varphi\mapsto P^M_tf(\varphi)`$ is continuous on $`C_{{\rm per},M}`$ (Feller).
(b) In the setting of Definition S6.1, for all $`s,t\ge0`$ and bounded Borel $`f:C(\mathbb R;\mathbb C)\to\mathbb R`$:
```math
\mathbb E\big[f(\psi(s+t))\,\big|\,\mathcal F_s\big]=(P^M_tf)(\psi(s))\quad\text{a.s.}
```
(c) $`\mathrm{Law}(\psi(t))=\mathrm{Law}(\Phi)P^M_t`$, and $`P^M_{s+t}=P^M_sP^M_t`$ (Chapman–Kolmogorov).
(d) $`\mathrm{Law}(\psi)=(\Psi_M)_*(\mathrm{Law}(\Phi)\otimes\mathfrak z_M)`$ on $`\mathcal P_M`$; it depends only on $`\mathrm{Law}(\Phi)`$.
(e) (Identification with the kernel of Theorem S9.) For every isonormal pair $`W'`$ on any probability space, $`t\ge0`$ and
$`\varphi\in C_{{\rm per},M}`$: $`P^M_t(\varphi,\cdot)=\mathrm{Law}(\Psi_M(\varphi,z_M[W'])(t))`$. In particular the kernel $`P^L_t`$ of Theorem S9
(built from the extended solution map of [R5] and the law of $`z_L`$) is the kernel $`P^L_t`$ of (a).

*Proof.* (a) $`(\varphi,z)\mapsto\mathbf 1_B(\Psi_M(\varphi,z)(t))`$ is Borel on $`C_{{\rm per},M}\times \mathcal Z_M`$ (evaluation at time $`t`$ is continuous
$`\mathcal P_M\to C(\mathbb R;\mathbb C)`$), so $`\varphi\mapsto P^M_t(\varphi,B)`$ is Borel on the closed set $`C_{{\rm per},M}`$ (Tonelli), and
$`\varphi\mapsto\delta_\varphi(B)`$ is Borel on its complement. $`\Psi_M(\varphi,z)(0)=\varphi`$ and $`\Psi_M(\varphi,z)(t)\in C_{{\rm per},M}`$. Feller:
continuity of $`\Psi_M`$ in $`\varphi`$ and dominated convergence. (b) Apply SF4(c) (in Lean `InfiniteVolume.conditional_markov_from_restart`) with
$`\mathcal A:=\mathcal F_s`$, $`\xi:=\psi(s)`$ ($`\mathcal A`$-measurable by Lemma S6.2(b); for $`s=0`$, $`\xi=\Phi`$), $`\eta:=z_M[\theta_sW]`$
($`\mathcal G_{(s,\infty)}`$-measurable, hence independent of $`\mathcal F_s`$ by Lemma S1.4(c), including its case $`s=0`$, where
$`\theta_0W=W`$ and $`\mathcal F_0=\sigma(\Phi)\vee\mathcal N`$; of law $`\mathfrak z_M`$ by Lemma S3.7(c))
and $`\Upsilon_f(\varphi',z'):=f(\Psi_M(\varphi',z')(t))`$: by Lemma S6.2(c), $`f(\psi(s+t))=\Upsilon_f(\xi,\eta)`$ a.s., and
$`\int\Upsilon_f(\psi(s),z')\,\mathfrak z_M(\mathrm dz')=(P^M_tf)(\psi(s))`$. (c) Take expectations in (b) with $`s=0`$; for Chapman–Kolmogorov take
$`\Phi\equiv\varphi`$ and expectations in (b). (d) $`\Phi\perp z_M`$, so $`\mathrm{Law}(\Phi,z_M)=\mathrm{Law}(\Phi)\otimes\mathfrak z_M`$ (SF4(d)).
(e) $`(\Psi_M(\varphi,\cdot)(t))_*\mathrm{Law}(z_M[W'])=(\Psi_M(\varphi,\cdot)(t))_*\mathfrak z_M`$ (Theorem S3.6(c)). Theorem S9's kernel is
$`\mathbb P(\Psi_L(\varphi,z_L[W])(t)\in\cdot)`$ on $`C_{{\rm per},L}`$ and $`\delta_\varphi`$ off it, so the first claim with $`W'=W`$ applies. $`\square`$

*Remark.* (b) is the Markov property with respect to the noise filtration, for deterministic times and
bounded measurable tests; strong Markov properties are not needed anywhere in the formalization. By (e), Theorem S9 of Part II
is a statement about the kernels $`P^M_t`$ defined here (equivalently, by (c): $`\Phi\sim\mu_M`$ independent of $`W`$ implies
$`\mathrm{Law}(\psi(t))=\mu_M`$). In the Lean proof of (b) through `InfiniteVolume.conditional_markov_from_restart`, the restart map is defined
on the whole state space $`C(\mathbb R;\mathbb C)`$ as $`\mathsf R_{s,t}(x,\omega):=\Psi_M(x,z_M[\theta_sW](\omega))(t)`$ for $`x\in C_{{\rm per},M}`$ and $`\mathsf R_{s,t}(x,\omega):=x`$
otherwise, which matches the $`\delta_\varphi`$ convention of $`P^M_t`$ (§C.5).

**Proposition S6.4 (stationarity of path windows; given Theorem S9).** Let $`M\gt 0`$ and assume $`\mu_MP^M_t=\mu_M`$ for all
$`t\ge0`$ (Theorem S9). In the setting of Definition S6.1 with $`\mathrm{Law}(\Phi)=\mu_M`$: for all $`s\ge0`$ and $`a\in\mathbb R`$, the field
$`(t,x)\mapsto\psi(s+t,a+x)`$ has the same law on $`C([0,\infty)\times\mathbb R;\mathbb C)`$ as $`\psi`$. In particular
$`\mathrm{Law}(\psi(t))=\mu_M`$ for every $`t\ge0`$.

*Proof.* Let $`\mathbb L_M:=\mathrm{Law}(\psi)=(\Psi_M)_*(\mu_M\otimes\mathfrak z_M)`$ (Proposition S6.3(d)) and
$`\Theta_{s,a}\psi:=\psi(s+\cdot,a+\cdot)`$, a continuous map. *Time.* By Lemma S6.2(c), $`\Theta_{s,0}\psi=\Psi_M(\psi(s),z_M[\theta_sW])`$ a.s.;
$`\psi(s)`$ is $`\mathcal F_s`$-measurable and $`z_M[\theta_sW]`$ is $`\mathcal G_{(s,\infty)}`$-measurable, so they are independent (Lemma
S1.4(c)); $`\mathrm{Law}(\psi(s))=\mu_MP^M_s=\mu_M`$ (Proposition S6.3(c) and S9) and $`\mathrm{Law}(z_M[\theta_sW])=\mathfrak z_M`$. Hence
$`\mathrm{Law}(\Theta_{s,0}\psi)=(\Psi_M)_*(\mu_M\otimes\mathfrak z_M)=\mathbb L_M`$. *Space.* By Lemma S6.2(d), $`\Theta_{0,a}\psi=\Psi_M(\tau_a\Phi,\tau_az_M)`$,
where $`\tau_a\Phi\perp\tau_az_M`$, $`\mathrm{Law}(\tau_a\Phi)=\mu_M`$ (translation invariance of $`\mu_M`$: `InfiniteVolume.map_translate_gibbs`,
Deviation 17; $`\tau_a`$ maps $`C_{{\rm per},M}`$ onto itself) and
$`\mathrm{Law}(\tau_az_M)=\mathfrak z_M`$ (Lemma S3.7(a)); so $`\mathrm{Law}(\Theta_{0,a}\psi)=\mathbb L_M`$. *Both.* $`\Theta_{s,a}=\Theta_{0,a}\circ\Theta_{s,0}`$, so
$`\mathrm{Law}(\Theta_{s,a}\psi)=(\Theta_{0,a})_*\mathrm{Law}(\Theta_{s,0}\psi)=(\Theta_{0,a})_*\mathbb L_M=\mathbb L_M`$. $`\square`$

*Remark.* The proof needs neither the Markov property nor finite-dimensional stationarity plus continuity: the restart
identity exhibits the shifted path as the image, under the fixed map $`\Psi_M`$, of an independent pair with the
invariant law. (A stationarity criterion through finite-dimensional distributions is therefore not needed for this step; it would be the route if the law
of the path were not given by a single measurable map.) Only forward time shifts occur; that is all L747 uses.

**Corollary S6.5 (the inputs of Corollary 3.6, `measure:cor-Ltx-bound`, L736–752).** In the setting of Definition S6.1:
(a) (Given Theorem S9; $`\mathrm{Law}(\Phi)=\mu_M`$.) For every compact $`\mathcal K\subseteq[0,\infty)\times\mathbb R`$, $`s\ge0`$ and $`a\in\mathbb R`$, $`\sup_{\mathcal K+(s,a)}|\psi|`$ has the law of $`\sup_{\mathcal K}|\psi|`$. In
particular $`\sup_{[s,s+\frac12]\times[a-1,a+1]}|\psi|`$ has the law of $`\sup_{[\frac12,1]\times[-1,1]}|\psi|`$, for all $`s\ge0`$, $`a\in\mathbb R`$.
(b) (Unit-box tail, the step at L751 of the proof of Corollary 3.6; no Theorem S9, any law of $`\Phi`$.) For $`M\ge1`$ and $`\lambda\ge1`$:
$`\mathbb P\big(\sup_{[\frac12,1]\times[-1,1]}|\psi|\ge(C_p+1)(1+4eC_0\sqrt\lambda)\big)\le4e^{-\lambda}`$.
(c) (Realization independence; no Theorem S9.) $`\mathrm{Law}(\psi)`$ depends only on $`\mathrm{Law}(\Phi)`$ (Proposition S6.3(d)). Hence every probability in
Corollary 3.6 is the same for every solution of (eq-psiL) with $`\beta=0`$ whose datum has law $`\mu_M`$ and is
independent of the noise, in particular for each marginal process $`\psi_K,\psi_L`$ of the synchronous coupling
(Proposition S6.6), as used at L1149 and L1054–1059.

*Proof.* (a) $`\sup_{\mathcal K+(s,a)}|\psi|=\sup_{\mathcal K}|\Theta_{s,a}\psi|`$, a measurable functional of $`\Theta_{s,a}\psi`$; Proposition S6.4. For the
second claim use $`\mathcal K=[0,\frac12]\times[-1,1]`$ and the shifts $`(s,a)`$ and $`(\frac12,0)`$. (b) Corollary S5.3 (surely) and Theorem
S3.6(d) for the box $`[0,1]\times[-2,2]`$ (four unit boxes, $`A_M=16`$). (c) Proposition S6.3(d). $`\square`$

*Remark (what the paper adds).* From (a), (b) and a covering of $`[0,T]\times[-R,R]`$ by translates of the base window, Lemma 2.7
(`prelim:lem-maximum-tail`) gives (eq-Ltx-bound) (paper's proof, L747–751, unchanged; in Lean
`InfiniteVolume.Stochastic.cor_Ltx_bound_of_invariant`). The proof of Lemma 3.14 uses the
corollary only on fixed windows ($`[0,4]\times[j,j+1]`$ at L1149; $`\{0\}\times I_j`$ at L1054–1059), which follow from (a), (b) and a
union bound over at most $`16`$ translates; see §B.13(ii).

**Proposition S6.6 (synchronous coupling; L1067–1075).** Let $`K\ge L\gt 0`$ and let $`\gamma`$ be a Borel probability measure on
$`C(\mathbb R;\mathbb C)^2`$ with marginals $`\mu_K,\mu_L`$. Let $`(\Omega,\mathcal F,\mathbb P)`$ carry an isonormal pair $`W`$ and a random pair
$`(\Phi_K,\Phi_L)\sim\gamma`$ with $`\sigma(\Phi_K,\Phi_L)\perp\sigma(W)`$ (SF3: product space; redefine $`\Phi_M:=0`$ on the null set
$`\{\Phi_M\notin C_{{\rm per},M}\}`$). For $`M\in\{K,L\}`$ let $`\psi_M:=\Psi_M(\Phi_M,z_M[W])`$, and let $`Z:=z_K-z_L`$,
$`r:=\psi_K-\psi_L-Z`$.
(a) For each $`M\in\{K,L\}`$, $`\psi_M`$ is the solution of (eq-psiL) with $`\beta=0`$ in volume $`M`$, with datum $`\Phi_M\sim\mu_M`$
independent of $`W`$, in the sense of Definition S6.1; so Lemma S6.2–Corollary S6.5 apply to $`\psi_K`$ and to $`\psi_L`$
separately. Given Theorem S9 for $`K`$ and $`L`$, $`\mathrm{Law}(\psi_M(t))=\mu_M`$ and hence
$`\mathrm{Law}(\psi_K(t),\psi_L(t))\in\Gamma(\mu_K,\mu_L)`$ for every $`t\ge0`$.
(b) $`\zeta_K`$ and $`\zeta_L`$ agree with $`\zeta`$ on $`(0,\infty)\times[-\pi L,\pi L]`$ (Lemma S1.7(b)).
(c) For every $`(t,x)`$, $`Z(t,x)=\sqrt2\,\zeta\big(k^K_{t,x}-k^L_{t,x}\big)`$ a.s., where
```math
\big(k^K_{t,x}-k^L_{t,x}\big)(r,y)=\mathbf 1_{0\lt r\lt t}\Big(\mathbf 1_{[-\pi K,\pi K)}(y)H^K_{t-r}(x,y)-\mathbf 1_{[-\pi L,\pi L)}(y)H^L_{t-r}(x,y)\Big),
```
which is the representation at L1156–1161. $`Z`$ is a continuous centred complex Gaussian field, $`Z=X_K-X_L`$ in the
notation of L1172–1182.
(d) $`(\Phi_K,\Phi_L)`$ is independent of $`(z_K,z_L)`$; the joint law of $`(\psi_K,\psi_L)`$ is the image of
$`\gamma\otimes\mathrm{Law}(z_K,z_L)`$ under $`(\Psi_K,\Psi_L)`$.

*Proof.* (a) Definition S6.1 for each $`M`$; Proposition S6.4. (b) Lemma S1.7(b). (c) Theorem S3.6(b) for $`M=K,L`$ and Lemma
S1.2(a). (d) $`(z_K,z_L)`$ is $`\sigma(W)`$-measurable; SF4(d). $`\square`$

*Remark.* (eq-Wasser-5), L1084–1088, is the whole-line form of (c). Restricted to $`\mathbb R\setminus[-\pi L,\pi L]`$, $`\zeta_K-\zeta_L`$ is
not a white noise (periodic copies of the same noise are correlated), so second moments must be computed with the
kernel of (c), as the paper does at L1150–1161. The pair $`(\psi_K,\psi_L)`$ itself need not be stationary; only its
marginals are.

**Lemma S6.7 (Duhamel inequality for $`r`$; replaces L1089–1106; Deviation 20).** In the setting of Proposition S6.6, for every $`\omega`$, every
$`T\gt 0`$ and all $`(t,x)\in[0,T]\times\mathbb R`$:
```math
|r(t,x)|^2\le\big[S_2(t)|\Phi_K-\Phi_L|^2\big](x)+2\Big[\mathcal D_2\big((|\psi_K|+|\psi_L|)^p|Z|\big)\Big](t,x),
```
where $`S_2(t)=e^{t(\Delta-2)}`$ is the whole-line semigroup with nonnegative kernel $`e^{-2t}g_t`$. This is the inequality at
L1103–1106 with $`C=2`$, which is what L1107–1114 consumes (with Lemma 3.12, `measure:lem-heat-CE`). The classical identity
(eq-Wasser-6) and the differential inequality (eq-Wasser-7) (L1092–1102) of the proof of Lemma 3.14
are not proved; this lemma, with Lemma S4.1(d) for the monotonicity, takes their place (Deviation 20, §B.1).

*Proof.* $`v_M:=\psi_M-z_M=v[\Phi_M,z_M]\in C([0,\infty);C_{{\rm per},M})`$, so $`r=v_K-v_L\in C([0,T];X)`$ and, by Definition S4.2,
$`r=S(\cdot)(\Phi_K-\Phi_L)+\mathcal D_1G`$ with $`G:=-(F\circ\psi_K-F\circ\psi_L)\in C([0,T];X)`$ (Lemma S4.1(f)). (On each $`C_{{\rm per},M}`$, $`S`$ is
the periodic semigroup, Lemma S2.3(b); this is the equation for $`\varrho_{K,L}`$ at L1089–1091.) Lemma S2.7 with $`a=1`$ and
$`r(0)=\Phi_K-\Phi_L`$ (since $`Z(0)=0`$) gives $`|r|^2\le S_2(t)|\Phi_K-\Phi_L|^2+\mathcal D_2(2\mathrm{Re}(\bar rG))`$. Pointwise, with
$`r=(\psi_K-\psi_L)-Z`$,
```math
2\mathrm{Re}(\bar rG)=-2\mathrm{Re}\big(\overline{(\psi_K-\psi_L)}(F(\psi_K)-F(\psi_L))\big)+2\mathrm{Re}\big(\bar Z(F(\psi_K)-F(\psi_L))\big)\le2(|\psi_K|+|\psi_L|)^p|Z|
```
by Lemma S4.1(d), (c). Positivity of $`\mathcal D_2`$ (Lemma S2.4(b)) concludes. $`\square`$

**Lemma S6.8 ($`Z`$ on the interior rectangle; input to L1162–1171).** Let $`K\ge L\ge10`$, $`T\gt 0`$,
$`Q_L:=[0,T]\times[-\pi L/2,\pi L/2]`$, $`\kappa(t,x):=k^K_{t,x}-k^L_{t,x}`$, and
$`\Xi(\tau,x,y):=\mathbf 1_{[-\pi K,\pi K)}(y)H^K_\tau(x,y)-\mathbf 1_{[-\pi L,\pi L)}(y)H^L_\tau(x,y)`$ for $`\tau\gt 0`$, $`\Xi:=0`$ for $`\tau\le0`$. Then:
(a) For $`|x|\lt \pi L/2+1`$ and $`|y|\le\pi K`$, $`\Xi`$ is $`C^\infty`$ in $`(\tau,x)\in\mathbb R\times(-\pi L/2-1,\pi L/2+1)`$, and each derivative
$`\partial_\tau^a\partial_x^b\Xi`$ ($`a,b\le3`$) is bounded on $`(-\infty,T']\times[-\pi L/2-1,\pi L/2+1]\times[-\pi K,\pi K]`$ for every $`T'\gt 0`$ and
vanishes for $`\tau\le0`$.
(b) $`\kappa`$ satisfies the hypotheses of Lemma S3.10 on $`Q_L`$, with
$`\partial_t^a\partial_x^b\kappa(t,x)(r,y)=\mathbf 1_{0\lt r\lt t}(\partial_\tau^a\partial_x^b\Xi)(t-r,x,y)`$.
(c) Almost surely $`Z|_{Q_L}`$ is $`C^1`$ with continuous $`\partial_x\partial_tZ`$, and $`\partial_t^a\partial_x^bZ(t,x)=\sqrt2\zeta(\partial_t^a\partial_x^b\kappa(t,x))`$
a.s. for $`a,b\in\{0,1\}`$; in particular $`\mathbb E|\partial_t^a\partial_x^bZ(t,x)|^2=4\|\partial_t^a\partial_x^b\kappa(t,x)\|^2`$ and
$`\mathbb E\|\partial_t^a\partial_x^bZ\|^2_{L^2(Q_L)}=4\iint_{Q_L}\|\partial_t^a\partial_x^b\kappa\|^2`$. This is the precise form of "Itô's isometry" for
the derivatives at L1164.
(d) (Gaussian bound, uniform in $`K`$.) For every $`T\gt 0`$ there is $`C_T`$, depending only on $`T`$, such that for all $`K\ge L\ge10`$
and $`a,b\in\{0,1\}`$:
```math
\sup_{(t,x)\in Q_L}\|\partial_t^a\partial_x^b\kappa(t,x)\|_H^2\le C_T(1+L)\,e^{-L^2/C_T}.
```
Hence $`\sum_{a,b\in\{0,1\}}\mathbb E\|\partial_t^a\partial_x^bZ\|^2_{L^2(Q_L)}\le16\pi LT\,C_T(1+L)e^{-L^2/C_T}`$, which is the bound
$`C(1+L)^Ce^{-cL^2}`$ of L1162–1166 (with $`T=4`$), uniformly in $`K\ge L`$: the Gaussian tail of the heat kernel in the form
consumed. The Sobolev step (L1167–1171) remains the paper's.

*Proof.* (a) For $`\tau\gt 0`$ and $`|x|\lt \pi L/2+1=:\bar x`$, $`\Xi=\Xi_1+\Xi_2+\Xi_3`$ with
$`\Xi_1:=\mathbf 1_{[-\pi K,\pi K)\setminus[-\pi L,\pi L)}(y)q_\tau(x-y)`$,
$`\Xi_2:=\mathbf 1_{[-\pi K,\pi K)}(y)\sum_{m\ne0}q_\tau(x-y+2\pi mK)`$, $`\Xi_3:=-\mathbf 1_{[-\pi L,\pi L)}(y)\sum_{m\ne0}q_\tau(x-y+2\pi mL)`$ (the
$`m=0`$ terms of the two periodized kernels cancel for $`|y|\lt \pi L`$). Every argument $`w`$ of a $`q_\tau`$ here satisfies
$`|w|\ge\pi L/2-1\ge7`$, and $`|w|\ge\pi|m|L/2-1`$ in the $`m`$-th term of $`\Xi_2,\Xi_3`$. By Lemma S2.1(d), for $`\tau\in(0,T]`$ and such $`w`$,
$`|\partial_\tau^a\partial_w^bq_\tau(w)|\le C_{a,b,T}\tau^{-(1+2a+b)/2}e^{-w^2/(8\tau)}\le C'_{a,b,T}e^{-w^2/(16T)}`$ (using
$`\tau^{-j}e^{-w^2/(16\tau)}\le C_jw^{-2j}`$ and $`|w|\ge1`$), which is summable over the images and tends to $`0`$ as $`\tau\downarrow0`$
together with all derivatives. Hence $`\Xi`$ extended by $`0`$ is smooth across $`\tau=0`$ with the stated bounds. (b) $`\kappa(t,x)(r,y)=\Xi(t-r,x,y)`$
for all $`r\gt 0`$, $`|y|\le\pi K`$, and $`\kappa(t,x)`$ vanishes for $`|y|\gt \pi K`$. On the bounded domain $`(0,T+1)\times[-\pi K,\pi K]`$ the
difference quotients of $`\Xi(t-\cdot,x,\cdot)`$ in $`t`$ and in $`x`$ are bounded by the suprema of the next derivatives (mean value
theorem), so by dominated convergence the $`H`$-valued partial derivatives exist and are given by the differentiated
kernels; bounded derivatives up to order $`(2,2)`$ give Lipschitz continuity of $`\kappa,\partial_t\kappa,\partial_x\kappa,\partial_x\partial_t\kappa`$ in $`H`$.
(c) Lemma S3.10 gives a version $`Y`$ with the stated properties; $`Z(t,x)=\sqrt2\zeta(\kappa(t,x))`$ a.s. for each $`(t,x)`$
(Proposition S6.6(c)), and $`Y,Z`$ are continuous on $`Q_L`$, so $`Y=Z`$ on $`Q_L`$ almost surely. (d) For $`\tau\in(0,T]`$, $`|w|\ge1`$ and
$`a,b\le1`$, the bound in (a) reads $`|\partial_\tau^a\partial_w^bq_\tau(w)|\le c_Te^{-w^2/(16T)}`$ with $`c_T`$ depending only on $`T`$. Let
$`(t,x)\in Q_L`$, so $`|x|\le\pi L/2`$. Then $`\|\partial_t^a\partial_x^b\kappa(t,x)\|^2\le3\sum_{i=1}^3\int_0^T\!\int|\partial_\tau^a\partial_x^b\Xi_i(\tau,x,y)|^2\mathrm dy\,\mathrm d\tau`$,
and: in $`\Xi_1`$, $`|y|\ge\pi L`$, so $`|w|=|x-y|\ge\pi L/2`$ and the term is at most
$`Tc_T^2\int_{|w|\ge\pi L/2}e^{-w^2/(8T)}\mathrm dw\le Tc_T^2\sqrt{8\pi T}\,e^{-\pi^2L^2/(32T)}`$; in $`\Xi_2`$, $`|y|\le\pi K`$ and $`|x|\le\pi K/2`$ give
$`|x-y+2\pi mK|\ge2\pi|m|K-\tfrac32\pi K\ge\pi|m|K/2`$, so $`|\partial\Xi_2|\le c_T\sum_{m\ne0}e^{-\pi^2m^2K^2/(64T)}\le c'_Te^{-\pi^2K^2/(64T)}`$, and
integrating over $`|y|\le\pi K`$, $`\tau\le T`$ gives at most $`2\pi KTc'^2_Te^{-\pi^2K^2/(32T)}\le c''_Te^{-\pi^2L^2/(64T)}`$ (as $`K\ge L`$); in $`\Xi_3`$,
$`|y|\le\pi L`$ gives $`|x-y+2\pi mL|\ge\pi|m|L/2`$ and in the same way at most $`2\pi LTc'^2_Te^{-\pi^2L^2/(32T)}`$. Summing, and taking
$`C_T\ge64T/\pi^2`$ large, gives (d); the consequence follows from (c) and $`|Q_L|=\pi LT`$. $`\square`$

---

# Part II: finite-dimensional Langevin invariance and the Galerkin limit

**Goal of Part II.** Theorem S9 (§9): *for every $`t\ge0`$,* $`\mu_LP^L_t=\mu_L`$, where $`P^L_t`$ is the transition
kernel of the continuum solution of the $`\beta=0`$ stochastic heat equation (it coincides with the kernel of
Part I, Proposition S6.3); equivalently, if $`\Phi\sim\mu_L`$ is independent of the noise, then
$`\mathrm{Law}\psi(t)=\mu_L`$ (Corollary S9.6). All real $`p\gt 1`$ and all real $`L\gt 0`$; constants may depend on
$`p,L,N`$ (fixed-volume statement; no uniformity in $`L`$ is claimed or needed).

**Route.** §7: on a Euclidean space $`E`$, a potential $`U`$ satisfying (U1)–(U4) below; the Gibbs law
$`\nu\propto e^{-U}`$ is *exactly* invariant under the Gaussian-momentum-refresh kernel built from the
auxiliary Hamiltonian $`\mathscr H(q,\xi)=U(q)+|\xi|^2/2`$ (Liouville); the refresh chain driven by Brownian
increments is stationary, which gives all moments, and converges in $`L^1(\mathbb P)`$, with rate
$`h^{1/2}`$, to the pathwise solution of $`q(t)=q_0+\sqrt2B(t)-\int_0^t\nabla U(q)`$; hence $`\nu`$ is
invariant for this equation (Theorem S7.9). §8: the Galerkin stochastic heat equation is this
equation for the Galerkin energy $`U_N`$ in Fourier coordinates, with the normalizations of
$`\mathfrak g_L`$; its Gibbs law is the measure $`\nu_N`$ of PF Lemma 6.2, written on the common Gaussian field
(Corollary S8.7). §9: $`N\to\infty`$ at fixed $`L`$ by an $`L^2`$ comparison that uses only the monotonicity
of $`F`$, plus Gaussian $`L^{2p}`$ bounds for the high modes of the linear part; Theorem S9.

**Two features of the route** (§II.B, items 1 and 2):
(a) the drift $`-\nabla U_N`$ is *monotone* (the Galerkin potential is convex), so the chain-to-SDE
convergence needs no localization at all; (b) in §9 the Galerkin solutions are compared with the
continuum solution in $`L^2(\mathbb T_L)`$ through the monotonicity of $`F`$, not in $`C(\mathbb T_L)`$ through
heat smoothing of $`S(r)\Pi_N`$; the projected linear objects are shown to converge in
$`L^{2p}(\Omega\times[0,T]\times\mathbb T_L)`$, not uniformly on compact windows (which Theorem S9 does
not need; Remark 9.7 indicates how to get it). Neither uses a maximum principle for $`\Pi_NF`$ or a
bound of $`\Pi_N`$ on $`C(\mathbb T_L)`$ uniform in $`N`$.

Results of Part II:

| No. | Content |
|---|---|
| Lemma S7.1 | Gronwall inequality for piecewise $`C^1`$ curves with a one-sided bound |
| Lemma S7.2 | the Gibbs law $`\nu=\mathsf Z_U^{-1}e^{-U}\,\mathrm dq`$: normalization, polynomial moments |
| Lemma S7.3 | auxiliary Hamiltonian flow $`\mathcal T`$: global, continuous, preserves $`e^{-\mathscr H}\,\mathrm dq\,\mathrm d\xi`$ |
| Prop. S7.4 | exact invariance of the Gaussian-momentum-refresh kernel: $`\nu\mathcal Q_\tau=\nu`$ |
| Lemma S7.5 | one-step expansion $`\mathcal T^{\rm q}_\tau(q,\xi)=q+\tau\xi-\frac{\tau^2}2\nabla U(q)+r_\tau`$, $`\lvert r_\tau\rvert\le C_1\tau^3(1+\lvert q\rvert+\lvert\xi\rvert)^{m_*}`$ |
| Lemma S7.6 | pathwise Langevin equation: global existence, uniqueness, continuous solution map $`\mathrm{Lan}_U`$ |
| Lemma S7.7 | refresh chain driven by Brownian increments: stationarity, independence, moments |
| Prop. S7.8 | $`\mathbb E\lvert q_{\lfloor t/h\rfloor}-q(t)\rvert\le C_8h^{1/2}`$ |
| Thm. S7.9 | finite-dimensional Langevin invariance: $`\mathrm{Law}q(t)=\nu`$ |
| Lemma S8.1 | $`F(z)=\lvert z\rvert^{p-1}z`$ for real $`p\gt 1`$: $`C^1`$, Lipschitz bound, monotonicity, potential $`V_p\in C^2`$ |
| Lemma S8.2 | the Galerkin potential $`U_N`$ satisfies (U1)–(U4) ($`m=p`$, $`c_U=\frac12`$, $`C_U=0`$, $`K_U=0`$) |
| Lemma S8.3 | its Gibbs law is the measure $`\nu_N`$ of PF Lemma 6.2 (= low-mode law of $`\mu_{L,N}`$, not of $`\mu_L`$) |
| Lemma S8.4 | Brownian modes form a standard Brownian motion on $`E_N`$; OU modes: integral identity, Gaussian law, variances |
| Lemma S8.5 | the Galerkin stochastic heat equation as the equation of §7 in Fourier coordinates |
| Thm. S8.6 | Galerkin invariance: $`\mathrm{Law}a(t)=\nu_N`$ |
| Cor. S8.7 | the weighted identity on the common Gaussian field $`\Phi\sim\mathfrak g_L`$ |
| Lemma S9.1 | the linear part $`S(t)\Phi+z_L(t)`$ has law $`\mathfrak g_L`$; Gaussian $`L^{2p}`$ bound of its high modes |
| Lemma S9.2 | Fourier coefficients of the continuum solution; the Duhamel part has summable coefficients |
| Lemma S9.3 | deterministic comparison by monotonicity: $`\lvert\delta a(t)\rvert\le\int_0^t\lVert F(\Pi_N\psi)-F(\psi)\rVert_{L^2}`$ |
| Lemma S9.4 | the high-mode nonlinear error |
| Prop. S9.5 | $`\widehat{\psi_N(t)}(n)\to\widehat{\psi(t)}(n)`$ in probability |
| **Thm. S9** | $`\mu_LP^L_t=\mu_L`$ for all $`t\ge0`$ |
| Cor. S9.6 | $`\Phi\sim\mu_L`$ independent of the noise $`\Rightarrow`$ $`\mathrm{Law}\psi(t)=\mu_L`$ |

Logical order: §7 is self-contained (finite-dimensional, uses only PF interface I5 and the standard
facts below). §8 uses §7, PF (G), PF Lemmas 6.2, 7.3 and [R1]–[R4] of §II.D ([R3], [R4] only for the
interpretation in Lemma S8.5(b)). §9 uses §8, PF Lemmas 7.2, 7.3, 12.1 and [R1]–[R5].

---

## II.0 Conventions and standard facts of Part II

**Notation** (Part I §1.1; PF $`=`$ [`docs/notes/periodic-flow-strichartz.md`](periodic-flow-strichartz.md)). The volume $`L\gt 0`$ and real $`p\gt 1`$
are fixed. $`\mathbb Z_L=L^{-1}\mathbb Z`$, $`\langle n\rangle=(1+n^2)^{1/2}`$, $`\lambda_n:=\langle n\rangle^2`$,
$`e_n(x)=(2\pi L)^{-1/2}e^{inx}`$ ($`n\in\mathbb Z_L`$), and $`\widehat f(n):=\int_{-\pi L}^{\pi L}f\,\overline{e_n}\,\mathrm dx`$, defined for
every $`f\in C(\mathbb R;\mathbb C)`$ and continuous in $`f`$ (compact-open topology). For $`2\pi L`$-periodic $`f`$ it equals
PF's $`\mathcal F_n(f)=\int_0^{2\pi L}f\overline{e_n}`$ and Lean's `coeff L k` with $`k=Ln\in\mathbb Z`$; PF (G), PF Lemma 12.1
and the Lean declarations are used with this identification (all measures involved are concentrated on
periodic functions). $`C_{{\rm per},L}\subseteq C(\mathbb R;\mathbb C)`$ is the closed set of continuous $`2\pi L`$-periodic functions;
on it the compact-open and sup-norm topologies agree. $`\|\cdot\|_\infty`$ is the sup norm (Part I's $`\|\cdot\|`$ on
$`X=BUC(\mathbb R;\mathbb C)`$), $`\|\psi\|_T:=\sup_{t\le T}\|\psi(t)\|_\infty`$, and $`\|\cdot\|_{L^q}`$ the norm of $`L^q(-\pi L,\pi L)`$.
$`S(t)=S_1(t)=e^{t(\partial_x^2-1)}`$ and the Duhamel operator $`\mathcal D_1`$ are those of Part I (Lemmas S2.3, S2.4), with
$`\mathcal D_1G(t,x)=\int_0^t(S(t-s)G(s))(x)\,\mathrm ds`$. $`F(z)=|z|^{p-1}z`$, $`V_p(z):=|z|^{p+1}/(p+1)`$, and
$`V(f):=\int_{-\pi L}^{\pi L}V_p(f)\,\mathrm dx`$ (for periodic $`f`$ the Lean `gibbsPotential p L`). *Galerkin truncation*
(following PF, to reuse its Lean objects): $`\mathcal I_N:=\{n\in\mathbb Z_L:|n|\lt N\}`$ (Lean `modes L N` via $`k=Ln`$),
$`d_N:=\sharp \mathcal I_N\le2NL+1`$, and the Galerkin projection $`\Pi_Nf:=\sum_{n\in\mathcal I_N}\widehat f(n)e_n`$ (PF's $`P_N`$, Lean
`proj L N`; renamed because Part I's $`P_M`$ is the periodization of test functions); limits $`N\to\infty`$ are along
dyadic $`N=2^j`$ ($`j\in\mathbb N_0`$). Two numbers recur:
```math
\delta_N:=\sum_{n\in\mathbb Z_L\setminus\mathcal I_N}\lambda_n^{-1},\qquad\sigma_N^2:=(2\pi L)^{-1}\delta_N;\qquad\delta_N,\sigma_N\to0\ (N\to\infty),
```
because $`\sum_{n\in\mathbb Z_L}\lambda_n^{-1}=\sum_{k\in\mathbb Z}(1+k^2/L^2)^{-1}\lt \infty`$. *Measures.* $`\mathfrak g_L`$ and $`\mu_L=\varsigma_L\,\mathfrak g_L`$
with $`\varsigma_L:=\mathsf Z_L^{-1}e^{-V}`$ (tex L77–80); the coefficient law (G) (PF §1.2): under $`\mathfrak g_L`$ the
$`g_n:=\langle n\rangle\widehat\varphi(n)`$, $`n\in\mathbb Z_L`$, are independent standard complex Gaussians (the $`g_n`$ of tex L72–76,
$`\mathbb E|g_n|^2=2`$); the truncated measures $`\mu_{L,N}=\varsigma_N\,\mathfrak g_L`$ with $`\varsigma_N:=\mathsf Z_N^{-1}e^{-V(\Pi_N\cdot)}`$ (PF
Lemma 7.3, where they are called $`\rho_N`$, $`\rho`$; renamed because Part I's $`\rho`$ is a mollifier). A *standard
complex Gaussian* is $`X+iY`$ with $`X,Y`$ independent $`N(0,1)`$ (`InfiniteVolume.stdComplexGaussian`). *Probability*
(Part I): $`(\Omega,\mathcal F,\mathbb P)`$ carries the isonormal pair $`W`$; $`\mathcal G:=\mathcal G_\infty=\sigma(W)\vee\mathcal N`$ (Part I
Definition S1.3); a random element independent of $`\sigma(W)`$ is independent of $`\mathcal G`$ (Part I SF4(b)). The Part I
interfaces are stated in §II.D and cited as [R1]–[R5]. *Data.* As in Part I, a random initial datum is written $`\Phi`$
(on $`\bar\Omega`$ in §§8–9 it is the canonical coordinate) and a deterministic one $`\varphi_0`$ (Part I writes $`\varphi`$); a bare
$`\varphi`$ is a variable of integration, as in $`\mathfrak g_L(\mathrm d\varphi)`$ or "$`g_n=\langle n\rangle\widehat\varphi(n)`$ under $`\mathfrak g_L`$".

**Standard facts** (in addition to PF SF4–PF SF6, PF SF8, PF SF9, which are reused verbatim; PF SF8 is
used with bounded Lipschitz test functions, which its proof provides). Locations not independently
checked are marked.

- **SF-A (non-autonomous ODE).** Let $`f:[0,\infty)\times\mathbb R^d\to\mathbb R^d`$ be continuous and
  locally Lipschitz in $`y`$, uniformly for $`t`$ in compacts. For every $`y_0`$ there is a unique maximal
  solution $`y\in C^1([0,T^*))`$ of $`y'=f(t,y)`$, $`y(0)=y_0`$; if $`T^*\lt \infty`$ then $`y`$ is unbounded on
  $`[0,T^*)`$. Reference: Teschl, *Ordinary Differential Equations and Dynamical Systems*, Thm. 2.2 and
  Cor. 2.15 (locations as in PF SF4); Hartman, *ODE*, Thm. II.1.1 and II.3.1 (not checked).
- **SF-B (Gaussian vectors).** Part I SF2 (a), (b), (d): characteristic functions, linear images, independence of
  uncorrelated blocks, joint Gaussianity of independent blocks, and the definition of jointly centred Gaussian
  families. (Listed once, in Part I; the label is kept for the citations below.)
- **SF-C (Gaussian moments).** If $`X\sim N(0,v)`$ and $`q\gt 0`$ then $`\mathbb E|X|^q=c^{\rm G}_qv^{q/2}`$ with
  $`c^{\rm G}_q=2^{q/2}\Gamma(\frac{q+1}2)/\sqrt\pi\lt \infty`$. Consequently, if $`\mathrm{Re}Z,\mathrm{Im}Z\sim N(0,v)`$
  (not necessarily independent) and $`q\ge2`$, then $`\mathbb E|Z|^q\le 2^{q/2}c^{\rm G}_qv^{q/2}`$
  (from $`(a^2+b^2)^{q/2}\le2^{q/2-1}(|a|^q+|b|^q)`$). Elementary.
- **SF-D (Brownian motion as a Gaussian process).** Let $`E`$ be a Euclidean space. A *standard Brownian
  motion on* $`E`$ is a process $`B:\Omega\times[0,\infty)\to E`$ with continuous paths and $`B(0)=0`$ for every
  $`\omega`$, such that the real processes $`\langle B(\cdot),u\rangle`$, $`u\in E`$, are jointly centred Gaussian with
  $`\mathbb E[\langle B(s),u\rangle\langle B(t),u'\rangle]=(s\wedge t)\langle u,u'\rangle`$. Then for
  $`0\le t_0\lt \dots\lt t_n`$ the increments $`B(t_{i+1})-B(t_i)`$ are independent with laws $`N(0,(t_{i+1}-t_i)I_E)`$,
  and $`\mathbb E|B(t)-B(s)|^q=m^\gamma_q|t-s|^{q/2}`$ with $`m^\gamma_q:=\int|\xi|^q\,\gamma_E(\mathrm d\xi)`$.
  *Proof.* The increments are a linear image of $`(B(t_i))_i`$, hence jointly Gaussian (SF-B); the
  covariance of $`\langle\Delta_i,u\rangle,\langle\Delta_j,u'\rangle`$ is
  $`\langle u,u'\rangle[t_{i+1}\wedge t_{j+1}-t_{i+1}\wedge t_j-t_i\wedge t_{j+1}+t_i\wedge t_j]=\delta_{ij}(t_{i+1}-t_i)\langle u,u'\rangle`$,
  which is block diagonal (SF-B). *Law on path space.* $`C([0,\infty);E)`$ with the compact-open topology is Polish,
  and its Borel $`\sigma`$-algebra is generated by the evaluations at rational times (PF SF9, same proof with
  $`[0,\infty)`$ and $`E`$ in place of $`\mathbb R`$ and $`\mathbb C`$; Part I SF5 states the analogue for $`C(T;\mathbb C)`$). These
  evaluations form a countable family, the cylinder sets over finitely many rational times form a
  $`\pi`$-system generating the Borel sets, and the finite-dimensional distributions are fixed by the Gaussian
  covariance (SF-B); by the $`\pi`$–$`\lambda`$ theorem (Billingsley, *Probability and Measure*, Thm. 3.3) the law of
  $`B`$ is determined. So "standard Brownian motion" is a property of the law together with the sure path
  properties.
- **SF-E (measure theory).** Part I SF6: Fubini–Tonelli, Fatou, dominated convergence, and joint measurability of
  Carathéodory functions. (Listed once, in Part I; the label is kept for the citations below.)
- **SF-F (freezing).** Let $`\mathcal G'\subseteq\mathcal F`$ be a sub-$`\sigma`$-algebra, $`Y:\Omega\to S`$ an
  $`\mathcal F`$-measurable random element of a measurable space $`S`$, independent of $`\mathcal G'`$, and
  $`\Upsilon:S\times\Omega\to[0,\infty]`$ $`\mathcal B(S)\otimes\mathcal G'`$-measurable. Then
  $`\mathbb E[\Upsilon(Y,\cdot)]=\int_S\mathbb E[\Upsilon(x,\cdot)]\,\mathrm{Law}(Y)(\mathrm dx)`$. *Proof.* For
  $`\Upsilon=\mathbf 1_{A\times G}`$ this is independence; both sides are measures in $`\Upsilon`$ on
  $`\mathcal B(S)\otimes\mathcal G'`$ agreeing on the $`\pi`$-system of rectangles; monotone class. (The expectation form of Part I
  SF4(c), stated for $`[0,\infty]`$-valued $`\Upsilon`$; kept because §9 uses it in this form.)
- **SF-G (laws and bounded Lipschitz tests).** Two Borel probability measures on a metric space that
  integrate every bounded Lipschitz function to the same value are equal (the Lipschitz functions
  $`\min\{1,k\mathrm{dist}(\cdot,O^c)\}`$ increase to $`\mathbf 1_O`$; PF SF8, step (1)). If $`X_j\to X`$ in
  probability and $`f`$ is bounded and Lipschitz, then
  $`\mathbb E|f(X_j)-f(X)|\le2\|f\|_\infty\mathbb P(|X_j-X|\gt \varepsilon)+\mathrm{Lip}(f)\varepsilon\to0`$.

Not used anywhere in Part II: Itô calculus, stochastic integrals with random integrands, martingales,
Girsanov, Kolmogorov's continuity theorem (except in the optional Remark 9.7), maximum principles, Schauder
theory, a bound on $`\Pi_N`$ in $`C(\mathbb T_L)`$ uniform in $`N`$, third derivatives of the potential.

---

## 7. Finite-dimensional Langevin dynamics

Throughout §7, $`E`$ is a Euclidean space (finite-dimensional real inner product space) of dimension
$`d\ge1`$, with norm $`|\cdot|`$, Lebesgue measure $`\mathrm dq`$ (normalized by an orthonormal basis), and
standard Gaussian $`\gamma_E(\mathrm d\xi)=(2\pi)^{-d/2}e^{-|\xi|^2/2}\,\mathrm d\xi`$. The phase space $`E\times E`$, with
points $`(q,\xi)`$ (position, momentum), carries the product inner product and the product Lebesgue measure.
§7 is self-contained; its letters ($`q,\xi,u,w,y,h,\tau,\dots`$) are local to it. The potential $`U:E\to\mathbb R`$
satisfies:

- **(U1)** $`U\in C^2(E)`$; $`\nabla U`$ denotes its gradient ($`\langle\nabla U(q),b\rangle=DU(q)[b]`$).
- **(U2)** there are $`c_U\gt 0`$, $`C_U\ge0`$ with $`U(q)\ge c_U|q|^2-C_U`$ for all $`q`$.
- **(U3)** there are $`A\ge1`$ and real $`m\ge1`$ with, for all $`q,q'`$,

  $`\displaystyle |\nabla U(q)-\nabla U(q')|\le A(1+|q|+|q'|)^{m-1}|q-q'|,\qquad|\nabla U(q)|\le A(1+|q|)^m,\qquad|U(q)|\le A(1+|q|)^{m+1}.`$

- **(U4)** there is $`K_U\ge0`$ with $`\langle\nabla U(q)-\nabla U(q'),q-q'\rangle\ge-K_U|q-q'|^2`$ for all $`q,q'`$.

Only (U1) uses second derivatives of $`U`$ (to make the Hamiltonian field $`C^1`$ for Liouville); all
estimates use the local Lipschitz bound (U3) of $`\nabla U`$. The application (§8) has $`K_U=0`$.

**Lemma S7.1 (Gronwall for piecewise $`C^1`$ curves).** Let $`T\gt 0`$, $`0=t_0\lt t_1\lt \dots\lt t_n=T`$, $`c\ge0`$,
let $`u:[0,T]\to E`$ be continuous with $`u|_{[t_{i-1},t_i]}\in C^1([t_{i-1},t_i];E)`$ for each $`i`$, and let
$`\varpi:[0,T]\to[0,\infty)`$ be bounded and Borel. If
$`\langle u(t),u'(t)\rangle\le c|u(t)|^2+\varpi(t)|u(t)|`$ for all $`t\in(t_{i-1},t_i)`$ and all $`i`$, then
```math
|u(t)|\le e^{ct}|u(0)|+\int_0^te^{c(t-s)}\varpi(s)\,\mathrm ds\qquad(0\le t\le T).
```

*Proof.* For $`\varepsilon\gt 0`$ put $`u_\varepsilon:=(|u|^2+\varepsilon^2)^{1/2}`$, continuous on $`[0,T]`$ and
$`C^1`$ on each $`[t_{i-1},t_i]`$, with
$`u_\varepsilon'=\langle u,u'\rangle/u_\varepsilon\le c|u|^2/u_\varepsilon+\varpi|u|/u_\varepsilon\le cu_\varepsilon+\varpi`$
on $`(t_{i-1},t_i)`$. Hence $`(e^{-cs}u_\varepsilon(s))'\le e^{-cs}\varpi(s)`$ there, and integrating the
continuous derivative over each piece and summing,
$`e^{-ct}u_\varepsilon(t)\le u_\varepsilon(0)+\int_0^te^{-cs}\varpi(s)\,\mathrm ds`$. Let $`\varepsilon\downarrow0`$. $`\square`$

**Lemma S7.2 (the Gibbs law).** Assume (U1), (U2). Then $`\mathsf Z_U:=\int_Ee^{-U}\,\mathrm dq\in(0,\infty)`$, and
$`\nu(\mathrm dq):=\mathsf Z_U^{-1}e^{-U(q)}\,\mathrm dq`$ is a Borel probability measure on $`E`$ with, for every real
$`k\ge0`$,
```math
\mathfrak m_k:=\int(1+|q|)^k\,\nu(\mathrm dq)\le\mathsf Z_U^{-1}e^{C_U}\int_E(1+|q|)^ke^{-c_U|q|^2}\,\mathrm dq\lt \infty,\qquad
\mathfrak n_k:=\iint(1+|q|+|\xi|)^k\,\nu(\mathrm dq)\gamma_E(\mathrm d\xi)\le2^{k}(\mathfrak m_k+m^\gamma_k)\lt \infty.
```

*Proof.* $`e^{-U}`$ is continuous and positive, so $`\mathsf Z_U\gt 0`$; $`e^{-U(q)}\le e^{C_U}e^{-c_U|q|^2}`$ gives the
finiteness of $`\mathsf Z_U`$ and the bound on $`\mathfrak m_k`$. For $`\mathfrak n_k`$ use $`(a+b)^k\le2^{k}(a^k+b^k)`$ for $`a,b\ge0`$ (valid for all
$`k\ge0`$) with $`a=1+|q|`$, $`b=|\xi|`$. $`\square`$

**Lemma S7.3 (the auxiliary Hamiltonian flow).** Assume (U1)–(U3). On $`E\times E`$ put
```math
\mathscr H(q,\xi):=U(q)+\tfrac12|\xi|^2,\qquad\mathcal J(q,\xi):=(\xi,-\nabla U(q)).
```
Then: (a) $`\mathcal J\in C^1(E\times E;E\times E)`$, $`\mathscr H\in C^1`$, $`D\mathscr H(z)[\mathcal J(z)]=0`$ for all $`z`$, and
$`\{\mathscr H\le R\}`$ is compact for every $`R\in\mathbb R`$; (b) $`\mathrm{tr}D\mathcal J\equiv0`$; (c) there is a
global flow $`\mathcal T:\mathbb R\times E\times E\to E\times E`$: $`t\mapsto\mathcal T_t(z)`$ is the unique global
solution of $`\dot z=\mathcal J(z)`$, $`z(0)=z`$; $`\mathcal T`$ is continuous, $`\mathcal T_{s+t}=\mathcal T_s\circ\mathcal T_t`$, and
$`\mathscr H\circ\mathcal T_t=\mathscr H`$; (d) for every $`t`$, $`\mathcal T_t`$ maps the measure
$`e^{-\mathscr H(q,\xi)}\,\mathrm dq\,\mathrm d\xi`$ to itself.

*Proof.* (a) $`\nabla U\in C^1`$ by (U1), so $`\mathcal J\in C^1`$. $`D\mathscr H(q,\xi)[(a,b)]=\langle\nabla U(q),a\rangle+\langle\xi,b\rangle`$,
so $`D\mathscr H(q,\xi)[\mathcal J(q,\xi)]=\langle\nabla U(q),\xi\rangle-\langle\xi,\nabla U(q)\rangle=0`$. By (U2),
$`\{\mathscr H\le R\}\subseteq\{c_U|q|^2+\frac12|\xi|^2\le R+C_U\}`$ is bounded, and it is closed.
(b) $`D\mathcal J(q,\xi)[(a,b)]=(b,-D^2U(q)a)`$. For an orthonormal basis $`(f_i)`$ of $`E`$, the vectors $`(f_i,0)`$,
$`(0,f_i)`$ form one of $`E\times E`$, and $`\langle D\mathcal J(f_i,0),(f_i,0)\rangle=\langle(0,-D^2Uf_i),(f_i,0)\rangle=0`$,
$`\langle D\mathcal J(0,f_i),(0,f_i)\rangle=\langle(f_i,0),(0,f_i)\rangle=0`$; so the trace vanishes (whether or not
$`D^2U`$ is symmetric). (c) PF SF4(i)–(iii) with the conserved coercive quantity $`\mathscr H`$: solutions
stay in the compact set $`\{\mathscr H\le\mathscr H(z)\}`$, hence are global (in Lean: `odeFlow_spec`,
`continuous_odeFlow`, `odeFlow_add`, `odeFlow_conserved` of PF interface I5 with $`M:=\mathscr H`$).
(d) By (b) and PF SF4(iv),(v), $`\det D\mathcal T_t\equiv1`$, and $`e^{-\mathscr H}\circ\mathcal T_t=e^{-\mathscr H}`$ by (c); PF SF5
(change of variables) gives the claim (in Lean: `det_fderiv_odeFlow` and `map_withDensity_odeFlow`
with density $`e^{-\mathscr H}`$). $`\square`$

**Proposition S7.4 (exact invariance of the refresh kernel).** Assume (U1)–(U3). For $`\tau\in\mathbb R`$
let $`\mathcal T^{\rm q}_\tau(q,\xi):=\mathrm{pr}_1\mathcal T_\tau(q,\xi)`$ (evolve the Hamiltonian flow from position $`q`$ and
momentum $`\xi`$ for time $`\tau`$, keep the position), a continuous map $`E\times E\to E`$, and
$`\mathcal Q_\tau(q,\mathrm dq'):=(\mathcal T^{\rm q}_\tau(q,\cdot))_*\gamma_E`$ (a Markov kernel on $`E`$). If $`q\sim\nu`$ and
$`\xi\sim\gamma_E`$ are independent, then $`\mathcal T^{\rm q}_\tau(q,\xi)\sim\nu`$, i.e. $`\nu\mathcal Q_\tau=\nu`$; moreover
$`\mathcal T_\tau(q,\xi)\sim\nu\otimes\gamma_E`$.

*Proof.* $`\mathrm{Law}(q,\xi)=\nu\otimes\gamma_E`$ has Lebesgue density
$`\mathsf Z_U^{-1}(2\pi)^{-d/2}e^{-U(q)-|\xi|^2/2}=\mathsf Z_U^{-1}(2\pi)^{-d/2}e^{-\mathscr H(q,\xi)}`$ on $`E\times E`$. By Lemma
S7.3(d) its image under $`\mathcal T_\tau`$ is itself; its first marginal is $`\nu`$. $`\mathcal T^{\rm q}_\tau`$ is continuous by
Lemma S7.3(c), so $`\mathcal Q_\tau`$ is a kernel. $`\square`$

No acceptance–rejection step and no approximate density balance enter: the invariance is exact for
every step length.

**Lemma S7.5 (one-step expansion; only the local Lipschitz bound of $`\nabla U`$).** Assume (U1)–(U3)
and put
```math
c_v:=(2A+1+2C_U)^{1/2},\qquad m_*:=\tfrac{m(m+1)}2,\qquad C_1:=\tfrac A6(2+c_v)^{m-1}c_v .
```
For $`0\lt \tau\le1`$ and $`q,\xi\in E`$ define $`r_\tau(q,\xi)`$ by
```math
\mathcal T^{\rm q}_\tau(q,\xi)=q+\tau\xi-\tfrac{\tau^2}2\nabla U(q)+r_\tau(q,\xi).
```
Then $`r_\tau`$ is continuous on $`E\times E`$ and
```math
|r_\tau(q,\xi)|\le C_1\tau^3(1+|q|+|\xi|)^{m_*},\qquad|\mathcal T^{\rm q}_\tau(q,\xi)-q|\le c_v\tau(1+|q|+|\xi|)^{(m+1)/2}.
```

*Proof.* Continuity of $`r_\tau`$ follows from that of $`\mathcal T^{\rm q}_\tau`$ and $`\nabla U`$. Let
$`(q(s),\xi(s)):=\mathcal T_s(q,\xi)`$, $`0\le s\le\tau`$ (so $`q(0)=q`$, $`\xi(0)=\xi`$). *Velocity bound.* By conservation of
$`\mathscr H`$, (U2) and (U3), $`\frac12|\xi(s)|^2=\mathscr H(q,\xi)-U(q(s))\le A(1+|q|)^{m+1}+\frac12|\xi|^2+C_U`$; since $`m+1\ge2`$
and $`1+|q|+|\xi|\ge1`$, each of $`(1+|q|)^{m+1}`$, $`|\xi|^2`$, $`1`$ is at most $`(1+|q|+|\xi|)^{m+1}`$, so
```math
|\xi(s)|\le b_0:=c_v(1+|q|+|\xi|)^{(m+1)/2},\qquad|q(s)-q|\le sb_0\le b_0 .
```
The second claim is the case $`s=\tau`$. *Taylor formula without third derivatives.* Since $`q'=\xi`$ and
$`\xi'=-\nabla U(q)`$ are continuous, $`q(s)=q+\int_0^s\xi(r)\,\mathrm dr`$ and $`\xi(r)=\xi-\int_0^r\nabla U(q(r'))\,\mathrm dr'`$,
hence by Fubini $`q(\tau)=q+\tau\xi-\int_0^\tau(\tau-r)\nabla U(q(r))\,\mathrm dr`$. Subtracting
$`\frac{\tau^2}2\nabla U(q)=\int_0^\tau(\tau-r)\nabla U(q)\,\mathrm dr`$,
```math
r_\tau(q,\xi)=-\int_0^\tau(\tau-r)\big[\nabla U(q(r))-\nabla U(q)\big]\,\mathrm dr .
```
By (U3) and $`|q(r)|\le|q|+b_0`$:
$`|\nabla U(q(r))-\nabla U(q)|\le A(1+2|q|+b_0)^{m-1}rb_0`$, and $`\int_0^\tau(\tau-r)r\,\mathrm dr=\tau^3/6`$. Finally
$`1+2|q|+b_0\le(2+c_v)(1+|q|+|\xi|)^{(m+1)/2}`$ (again because $`(m+1)/2\ge1`$), and
$`(m-1)\frac{m+1}2+\frac{m+1}2=m_*`$. $`\square`$

In the step variable $`h=\tau^2/2\in(0,\frac12]`$ this reads
$`\mathcal T^{\rm q}_{\sqrt{2h}}(q,\xi)=q+\sqrt{2h}\,\xi-h\nabla U(q)+r`$ with $`|r|\le2^{3/2}C_1h^{3/2}(1+|q|+|\xi|)^{m_*}`$, $`m_*=\frac{m(m+1)}2`$
(for $`U_N`$: $`m=p`$, Lemma S8.2), obtained from the local Lipschitz bound of $`\nabla U`$ and energy conservation alone.

**Lemma S7.6 (the pathwise Langevin equation).** Assume (U1), (U3), (U4). For every $`q_0\in E`$ and every
$`w\in C([0,\infty);E)`$ there is a unique $`q\in C([0,\infty);E)`$ with
```math
q(t)=q_0+w(t)-\int_0^t\nabla U(q(s))\,\mathrm ds\qquad\text{for all }t\ge0, \tag{7.1}
```
and $`|q(t)-w(t)|\le e^{K_Ut}|q_0|+\int_0^te^{K_U(t-s)}|\nabla U(w(s))|\,\mathrm ds`$. The solution map
$`\mathrm{Lan}_U:E\times C([0,\infty);E)\to C([0,\infty);E)`$, $`(q_0,w)\mapsto q`$, is continuous
(locally uniform topology on path space), hence Borel; so is $`(q_0,w)\mapsto\mathrm{Lan}_U(q_0,w)(t)`$.

*Proof.* *Reduction.* $`q`$ is a continuous solution of (7.1) iff $`y:=q-w`$ is $`C^1`$ with $`y(0)=q_0`$ and
$`y'=f(t,y):=-\nabla U(y+w(t))`$. The field $`f`$ is continuous, and by (U3), for $`|y|,|y'|\le b`$ and
$`t\le T`$, $`|f(t,y)-f(t,y')|\le A(1+2b+2\sup_{[0,T]}|w|)^{m-1}|y-y'|`$. SF-A gives a unique maximal
solution on $`[0,T^*)`$. *A priori bound.* By (U4),
$`\langle y,y'\rangle=-\langle y,\nabla U(y+w)-\nabla U(w)\rangle-\langle y,\nabla U(w)\rangle\le K_U|y|^2+|\nabla U(w(t))||y|`$,
and Lemma S7.1 (one piece) gives the stated bound on every $`[0,T]\subset[0,T^*)`$; so $`y`$ is bounded on
bounded intervals and $`T^*=\infty`$ by SF-A. *Uniqueness* of global solutions is part of SF-A (it also
follows from Lemma S7.1 with $`\varpi=0`$ applied to the difference, using (U4)). *Continuity.* Let
$`(q_0^j,w^j)\to(q_0,w)`$, fix $`T\gt 0`$, put $`\varepsilon_j:=w^j-w`$, $`q^j:=\mathrm{Lan}_U(q_0^j,w^j)`$,
$`q:=\mathrm{Lan}_U(q_0,w)`$, $`b:=\sup_{[0,T]}|q|`$, and $`\delta y_j:=(q^j-w^j)-(q-w)`$, so that
$`q^j=q+\delta y_j+\varepsilon_j`$, $`\delta y_j\in C^1`$, $`\delta y_j(0)=q_0^j-q_0`$ and
$`\delta y_j'=-[\nabla U(q+\delta y_j+\varepsilon_j)-\nabla U(q+\varepsilon_j)]-[\nabla U(q+\varepsilon_j)-\nabla U(q)]`$.
By (U4) and (U3),
$`\langle\delta y_j,\delta y_j'\rangle\le K_U|\delta y_j|^2+A(1+2b+|\varepsilon_j|)^{m-1}|\varepsilon_j||\delta y_j|`$, so by Lemma S7.1
$`\sup_{[0,T]}|q^j-q|\le e^{K_UT}\big(|q_0^j-q_0|+TA(2+2b)^{m-1}\sup_{[0,T]}|\varepsilon_j|\big)+\sup_{[0,T]}|\varepsilon_j|\to0`$
once $`\sup_{[0,T]}|\varepsilon_j|\le1`$. Path space is metrizable, so sequential continuity suffices;
evaluation at $`t`$ is continuous. $`\square`$

**Lemma S7.7 (the refresh chain driven by Brownian increments).** Assume (U1)–(U3). Let
$`(\Omega,\mathcal F,\mathbb P)`$ carry $`q_0\sim\nu`$ and a standard Brownian motion $`B`$ on $`E`$ independent of
$`q_0`$. For $`h\in(0,\frac12]`$ put $`\tau:=\sqrt{2h}\in(0,1]`$ and, for $`j\ge0`$,
```math
\xi_j:=h^{-1/2}\big(B((j+1)h)-B(jh)\big),\qquad q_{j+1}:=\mathcal T^{\rm q}_\tau(q_j,\xi_j),\qquad r_j:=r_\tau(q_j,\xi_j).
```
Then: (a) $`q_0,\xi_0,\xi_1,\dots`$ are independent, each $`\xi_j\sim\gamma_E`$, and $`q_j`$ is a Borel function of
$`(q_0,\xi_0,\dots,\xi_{j-1})`$; (b) $`(q_j,\xi_j)\sim\nu\otimes\gamma_E`$, in particular $`q_j\sim\nu`$, for every
$`j`$; (c) for every $`i\ge0`$,
```math
q_i=q_0+\sqrt2B(ih)-h\sum_{j\lt i}\nabla U(q_j)+\mathcal R_i,\qquad\mathcal R_i:=\sum_{j\lt i}r_j ;
```
(d) for real $`k\ge1`$, $`T\gt 0`$ and $`i\le T/h+1`$:
$`\|\mathcal R_i\|_{L^k(\mathbb P)}\le2^{3/2}(T+1)C_1\mathfrak n_{km_*}^{1/k}\,h^{1/2}`$ and
$`\|\nabla U(q_j)\|_{L^k(\mathbb P)}\le A\mathfrak m_{km}^{1/k}`$ for all $`j`$.

*Proof.* (a) SF-D: the increments over $`[jh,(j+1)h]`$ are independent $`N(0,hI_E)`$, and the whole family
is independent of $`q_0`$ because $`B`$ is. Measurability: $`\mathcal T^{\rm q}_\tau`$ is continuous. (b) Induction on $`j`$: by (a),
$`q_j`$ (a function of $`q_0,\xi_0,\dots,\xi_{j-1}`$) is independent of $`\xi_j`$; if $`q_j\sim\nu`$, then
$`(q_j,\xi_j)\sim\nu\otimes\gamma_E`$ and $`q_{j+1}=\mathcal T^{\rm q}_\tau(q_j,\xi_j)\sim\nu`$ by Proposition S7.4. (c) Lemma S7.5
with $`\tau\xi_j=\sqrt2(B((j+1)h)-B(jh))`$ and $`\tau^2/2=h`$; sum over $`j\lt i`$. (d) By Lemma S7.5 and (b),
$`\|r_j\|_{L^k}\le C_1\tau^3\mathfrak n_{km_*}^{1/k}`$, so by Minkowski $`\|\mathcal R_i\|_{L^k}\le iC_1\tau^3\mathfrak n_{km_*}^{1/k}`$, and
$`i\tau^3\le(T/h+1)(2h)^{3/2}\le2^{3/2}(T+1)h^{1/2}`$ for $`h\le1`$. The second bound is (U3) and (b). $`\square`$

*Where the moments come from.* Every moment of the chain is a moment of $`\nu\otimes\gamma_E`$, by exact
stationarity (b); no Lyapunov function, no a priori bound for the scheme and no taming of the
superlinear drift are needed.

**Proposition S7.8 (convergence of the refresh chain).** Assume (U1)–(U4), the setting of Lemma S7.7, and
let $`q:=\mathrm{Lan}_U(q_0,\sqrt2B)`$ (Lemma S7.6, applied pathwise). For $`T\gt 0`$ put, for real $`k\ge1`$,
```math
c_{\rm int}(k):=2^{3/2}(T+1)C_1\mathfrak n_{km_*}^{1/k}+\sqrt2(m^\gamma_k)^{1/k}+A\mathfrak m_{km}^{1/k},\qquad c_{\rm mom}(k):=2\mathfrak m_k^{1/k}+c_{\rm int}(k),
```
```math
C_8:=c_{\rm int}(1)+e^{K_UT}TA\,c_{\rm mom}(2m)^m\,c_{\rm int}(2).
```
Then for all $`h\in(0,\frac12]`$ and $`t\in[0,T]`$: $`\ \mathbb E|q_{\lfloor t/h\rfloor}-q(t)|\le C_8h^{1/2}`$.

*Proof.* *Step 1 (interpolation).* For $`t\in[0,T]`$ let $`i(t):=\lfloor t/h\rfloor`$, $`q^h(t):=q_{i(t)}`$ and
```math
\tilde q^h(t):=q_0+\sqrt2B(t)-\int_0^t\nabla U(q^h(s))\,\mathrm ds ,
```
a continuous process. At $`t=ih`$ the integral is $`h\sum_{j\lt i}\nabla U(q_j)`$, so $`\tilde q^h(ih)=q_i-\mathcal R_i`$ by
Lemma S7.7(c), and for $`t\in[ih,(i+1)h)`$:
```math
e^h(t):=q^h(t)-\tilde q^h(t)=\mathcal R_i-\sqrt2\big(B(t)-B(ih)\big)+(t-ih)\nabla U(q_i).
```
*Step 2 (moments).* By Lemma S7.7(d), SF-D ($`\|B(t)-B(ih)\|_{L^k}\le(m^\gamma_k)^{1/k}h^{1/2}`$) and $`h\le h^{1/2}`$,
$`\|e^h(t)\|_{L^k}\le c_{\rm int}(k)h^{1/2}`$. Since $`1+|q^h|+|\tilde q^h|\le2(1+|q_{i(t)}|)+|e^h|`$ and $`q_{i(t)}\sim\nu`$,
$`\|1+|q^h(t)|+|\tilde q^h(t)|\|_{L^k}\le c_{\rm mom}(k)`$. *Step 3 (pathwise Gronwall).* Let $`u:=\tilde q^h-q`$.
The Brownian terms cancel: $`u(t)=-\int_0^t[\nabla U(q^h(s))-\nabla U(q(s))]\,\mathrm ds`$. So $`u(0)=0`$, and on each
$`[ih,(i+1)h]\cap[0,T]`$ the map $`u`$ is $`C^1`$ with $`u'=-[\nabla U(q_i)-\nabla U(q)]`$ (the integrand
$`\nabla U(q^h(s))=\nabla U(q_i)`$ on $`[ih,(i+1)h)`$ is continuous there, and one point does not change an integral).
Writing $`\nabla U(q_i)-\nabla U(q)=[\nabla U(\tilde q^h)-\nabla U(q)]+[\nabla U(q^h)-\nabla U(\tilde q^h)]`$ and using (U4)
for the first bracket,
$`\langle u,u'\rangle\le K_U|u|^2+\varpi|u|`$ with $`\varpi(t):=|\nabla U(q^h(t))-\nabla U(\tilde q^h(t))|`$, which is bounded on
$`[0,T]`$ for each $`\omega`$, piecewise continuous in $`t`$ and jointly measurable. Lemma S7.1 gives
$`\sup_{t\le T}|u(t)|\le e^{K_UT}\int_0^T\varpi(s)\,\mathrm ds`$. By (U3), $`(1+x)^{m-1}\le(1+x)^m`$, Cauchy–Schwarz and Step 2,
```math
\mathbb E\varpi(s)\le A\,\big\|(1+|q^h(s)|+|\tilde q^h(s)|)^{m}\big\|_{L^2}\|e^h(s)\|_{L^2}\le A\,c_{\rm mom}(2m)^m\,c_{\rm int}(2)\,h^{1/2},
```
so by Tonelli $`\mathbb E\sup_{t\le T}|u(t)|\le e^{K_UT}TAc_{\rm mom}(2m)^mc_{\rm int}(2)h^{1/2}`$. *Step 4.* $`q^h(t)-q(t)=e^h(t)+u(t)`$;
take expectations, using Step 2 with $`k=1`$. $`\square`$

**Theorem S7.9 (finite-dimensional Langevin invariance).** Assume (U1)–(U4). Let $`(\Omega,\mathcal F,\mathbb P)`$
carry a random $`q_0\in E`$ with law $`\nu=\mathsf Z_U^{-1}e^{-U}\,\mathrm dq`$ and a standard Brownian motion $`B`$ on $`E`$
independent of $`q_0`$, and let $`q:=\mathrm{Lan}_U(q_0,\sqrt2B)`$ be the pathwise solution of
```math
q(t)=q_0+\sqrt2B(t)-\int_0^t\nabla U(q(s))\,\mathrm ds\qquad(t\ge0).
```
Then $`\mathrm{Law}q(t)=\nu`$ for every $`t\ge0`$. Equivalently, the Markov kernels
$`P^U_t(x,\cdot):=\mathrm{Law}\mathrm{Lan}_U(x,\sqrt2B)(t)`$ satisfy $`\nu P^U_t=\nu`$.

*Proof.* $`t=0`$ is trivial. Fix $`t\gt 0`$, take $`T:=t`$, and let $`f:E\to\mathbb R`$ be bounded and Lipschitz. By Lemma S7.7(b),
$`\mathbb Ef(q_{\lfloor t/h\rfloor})=\int f\,\mathrm d\nu`$ for every $`h\in(0,\frac12]`$, so by Proposition S7.8,
$`|\mathbb Ef(q(t))-\int f\,\mathrm d\nu|\le\mathrm{Lip}(f)C_8h^{1/2}\to0`$. SF-G gives $`\mathrm{Law}q(t)=\nu`$.
$`P^U_t`$ is a kernel and $`\mathrm{Law}q(t)=\int P^U_t(x,\cdot)\,\nu(\mathrm dx)`$ by Lemma S7.6 (Borel solution
map) and SF-F with $`\mathcal G'=\sigma(B)`$. $`\square`$

The conclusion depends only on $`\mathrm{Law}(q_0,B)=\nu\otimes\mathbb W_E`$ ($`\mathbb W_E`$ the law of a
standard Brownian motion on $`E`$, SF-D); the chain is an auxiliary device built on the same probability
space from the same Brownian path, and is not part of the statement.

> **Remark 7.10 (on the route).** (i) One might expect to need a "localized deterministic Gronwall
> argument". Hypothesis (U4) makes localization unnecessary: the drift is one-sided Lipschitz, so the error equation in Step 3 is globally stable, and
> only the *defect* $`\varpi`$ needs the local Lipschitz constant, which is integrated against stationary
> moments of the chain; no moment of the solution $`q`$ itself is used. For the Galerkin potential (U4) holds
> with $`K_U=0`$ (Lemma S8.2(d)), because $`V`$ is convex. Without (U4) the argument would need a localization on
> $`\{\sup_{[0,T]}|q|\le b\}`$ plus non-explosion; it is not needed here. (ii) The rate $`h^{1/2}`$ comes from the
> $`h^{3/2}`$ one-step remainder summed over $`T/h`$ steps; nothing better is needed. (iii) Exact invariance
> (Proposition S7.4) is the whole point: errors are not accumulated in the density, only in the path, where
> they are controlled in $`L^1(\mathbb P)`$.

---

## 8. The Galerkin stochastic heat equation

**Lemma S8.1 (the nonlinearity for real $`p\gt 1`$).** Identify $`\mathbb C=\mathbb R^2`$ with the inner product
$`\mathrm{Re}(z\bar w)`$. Then:
(a) $`F\in C^1(\mathbb R^2;\mathbb R^2)`$, $`DF(0)=0`$ and $`\|DF(z)\|\le p|z|^{p-1}`$;
(b) $`|F(z)-F(w)|\le p\max(|z|,|w|)^{p-1}|z-w|`$;
(c) $`\mathrm{Re}\big[(F(z)-F(w))\overline{(z-w)}\big]\ge(|z|^p-|w|^p)(|z|-|w|)\ge0`$;
(d) $`V_p\in C^2`$ and $`DV_p(z)[h]=\mathrm{Re}(\overline{F(z)}h)`$, i.e. $`\nabla V_p=F`$.
((a)–(c) are Part I Lemma S4.1(a), (b), (d); the short proofs are kept for completeness. $`F`$ is not $`C^2`$ at $`0`$
for $`1\lt p\le2`$; no second derivative of $`F`$ is used anywhere.)

*Proof.* (a) For $`z\ne0`$, $`F`$ is smooth near $`z`$ with
$`DF(z)h=|z|^{p-1}h+(p-1)|z|^{p-3}\mathrm{Re}(\bar zh)z`$, so $`\|DF(z)\|\le p|z|^{p-1}`$. At $`0`$,
$`|F(h)|=|h|^p=o(|h|)`$, so $`DF(0)=0`$, and $`\|DF(z)\|\le p|z|^{p-1}\to0`$ gives continuity of $`DF`$ at $`0`$.
(b) PF SF13 on the segment $`[w,z]`$, on which $`|\cdot|\le\max(|z|,|w|)`$. (c) Expanding and using
$`\mathrm{Re}(z\bar w)\le|z||w|`$:
$`\mathrm{Re}[(F(z)-F(w))(\bar z-\bar w)]=|z|^{p+1}+|w|^{p+1}-(|z|^{p-1}+|w|^{p-1})\mathrm{Re}(z\bar w)\ge|z|^{p+1}+|w|^{p+1}-|z|^p|w|-|w|^p|z|=(|z|^p-|w|^p)(|z|-|w|)`$,
which is $`\ge0`$ since $`t\mapsto t^p`$ is increasing. (d) For $`z\ne0`$,
$`DV_p(z)[h]=|z|^{p-1}\mathrm{Re}(\bar zh)=\mathrm{Re}(\overline{F(z)}h)`$; at $`0`$,
$`V_p(h)=o(|h|)`$ and $`F(0)=0`$. So $`\nabla V_p=F`$, which is $`C^1`$ by (a). $`\square`$

**Lemma S8.2 (the Galerkin potential).** Fix $`N\gt 0`$. Let $`E_N:=\mathbb C^{\mathcal I_N}`$ (Lean `GalSpace L N`) with the
real inner product $`\langle a,b\rangle:=\mathrm{Re}\sum_{n\in\mathcal I_N}a_n\bar b_n`$, so $`|a|^2=\sum_n|a_n|^2`$
(Lean `galMass L N a`), $`\dim_{\mathbb R}E_N=2d_N`$, $`\{\delta_n,i\delta_n\}`$ is an orthonormal basis and the
Lebesgue measure is $`\prod_n\mathrm d\mathrm{Re}a_n\,\mathrm d\mathrm{Im}a_n`$ (the Lean `volume`). For
$`a\in E_N`$ put $`\check a:=\sum_{n\in\mathcal I_N}a_ne_n\in C_{{\rm per},L}`$ (Lean `ofGalB`), so $`\widehat{\check a}(n)=a_n`$ for
$`n\in\mathcal I_N`$, $`\|\check a\|_{L^2}=|a|`$ and $`\|\check a\|_\infty\le\alpha_N|a|`$ with $`\alpha_N:=(d_N/2\pi L)^{1/2}`$. Define
```math
U_N(a):=\tfrac12\sum_{n\in\mathcal I_N}\lambda_n|a_n|^2+V(\check a).
```
Then: (a) $`U_N\in C^2(E_N)`$ and $`\nabla U_N(a)=\big(\lambda_na_n+\widehat{F(\check a)}(n)\big)_{n\in\mathcal I_N}`$;
(b) $`U_N(a)\ge\frac12|a|^2`$, i.e. (U2) with $`c_U=\frac12`$, $`C_U=0`$;
(c) (U3) holds with $`m=p`$ and $`A=A_N:=1+N^2+(2\pi L)^{1/2}p\alpha_N^p+2\pi L\alpha_N^{p+1}`$;
(d) $`\langle\nabla U_N(a)-\nabla U_N(b),a-b\rangle\ge|a-b|^2`$, so (U4) holds with $`K_U=0`$.

*Proof.* For continuous periodic $`f`$ and $`b\in E_N`$, with $`c:=(\widehat f(n))_{n\in\mathcal I_N}`$,
```math
\mathrm{Re}\int_{-\pi L}^{\pi L}f\,\overline{\check b}\,\mathrm dx=\mathrm{Re}\sum_{n\in\mathcal I_N}\widehat f(n)\,\overline{b_n}=\langle c,b\rangle,\qquad|c|\le\|f\|_{L^2}\ \text{(Bessel)}. \tag{8.1}
```
(a) The quadratic part has gradient $`(\lambda_na_n)_n`$. The map $`(a,x)\mapsto V_p(\check a(x))`$ is $`C^2`$ in $`a`$ with
derivatives continuous in $`(a,x)`$ (Lemma S8.1(d); $`\check a(x)`$ is linear in $`a`$ and continuous in $`x`$), so
differentiation under the integral over a compact period interval (as in PF Lemma 6.1(a)) gives
$`a\mapsto V(\check a)\in C^2`$ and $`DV(\check a)[b]=\int\mathrm{Re}(\overline{F(\check a)}\check b)=\langle(\widehat{F(\check a)}(n))_n,b\rangle`$ by (8.1).
(b) $`V\ge0`$, $`\lambda_n\ge1`$. (c) $`\lambda_n\le1+N^2`$ on $`\mathcal I_N`$. By (8.1) and Lemma S8.1(b),
$`|(\widehat{F(\check a)-F(\check b)}(n))_n|\le\|F(\check a)-F(\check b)\|_{L^2}\le(2\pi L)^{1/2}p\,\alpha_N^p(|a|+|b|)^{p-1}|a-b|`$; similarly
$`|(\widehat{F(\check a)}(n))_n|\le(2\pi L)^{1/2}\alpha_N^p|a|^p`$ and $`0\le V(\check a)\le\frac{2\pi L}{p+1}\alpha_N^{p+1}|a|^{p+1}`$; since $`p\ge1`$,
these give the three bounds of (U3). (d) $`\sum_n\lambda_n|a_n-b_n|^2\ge|a-b|^2`$, and by (8.1) and Lemma S8.1(c),
$`\langle(\widehat{F(\check a)-F(\check b)}(n))_n,a-b\rangle=\mathrm{Re}\int(F(\check a)-F(\check b))\overline{(\check a-\check b)}\,\mathrm dx\ge0`$. $`\square`$

**Lemma S8.3 (the Galerkin Gibbs law).** Let $`\nu_N:=\mathsf Z_{U_N}^{-1}e^{-U_N(a)}\,\mathrm da`$ (Lemma S7.2). Then:
(a) $`\nu_N`$ is the measure $`\mathsf Z_N^{-1}e^{-V(\check a)}\gamma_N(\mathrm da)`$ of PF Lemma 6.2 (Lean `galGibbs p L N`),
where $`\gamma_N`$ is the law of $`a_0(\varphi):=(\widehat\varphi(n))_{n\in\mathcal I_N}`$ under $`\mathfrak g_L`$ and
$`\mathsf Z_N=\int e^{-V(\Pi_N\varphi)}\,\mathfrak g_L(\mathrm d\varphi)\in(0,1]`$; and $`\mathsf Z_{U_N}=\mathsf Z_N/c^\gamma_N`$ with
$`c^\gamma_N:=\prod_{n\in\mathcal I_N}\lambda_n/(2\pi)`$;
(b) $`\nu_N`$ is the law of $`a_0`$ under $`\mu_{L,N}=\varsigma_N\,\mathfrak g_L`$ (PF Lemma 7.3(a); Lean `map_toGal_truncGibbs`).

*Proof.* (a) By (G) and PF SF6(d), under $`\mathfrak g_L`$ the $`\mathrm{Re}a_{0,n},\mathrm{Im}a_{0,n}`$ ($`n\in\mathcal I_N`$)
are independent $`N(0,\lambda_n^{-1})`$, so $`\gamma_N`$ has Lebesgue density $`c^\gamma_N\exp(-\frac12\sum_n\lambda_n|a_n|^2)`$
(Lean `map_toGal_gff`), and $`\mathsf Z_N^{-1}e^{-V(\check a)}\gamma_N(\mathrm da)=\mathsf Z_N^{-1}c^\gamma_Ne^{-U_N(a)}\,\mathrm da`$;
both sides are probability measures ($`\Pi_N\varphi=(a_0(\varphi))^\vee`$), so the constants agree. (b) is PF Lemma 7.3(a). $`\square`$

*Caution* (PF Lemma 7.4). In general $`\nu_N\neq(a_0)_*\mu_L`$: the density of $`(a_0)_*\mu_L`$ with
respect to $`\gamma_N`$ is $`a\mapsto\mathsf Z_L^{-1}\mathbb E_{\mathfrak g_L}[e^{-V(\varphi)}\mid a_0(\varphi)=a]`$, which involves the
high modes, not $`\mathsf Z_N^{-1}e^{-V(\check a)}`$. Nothing below uses $`(a_0)_*\mu_L`$; the passage from $`\nu_N`$ to $`\mu_L`$ is
made on the common field $`\Phi\sim\mathfrak g_L`$ through the weights $`\varsigma_N\to\varsigma_L`$ (PF Lemma 7.3(b)).

**Lemma S8.4 (Brownian and Ornstein–Uhlenbeck modes).** Assume [R2]. Let $`\beta_n`$ ($`n\in\mathbb Z_L`$) be the
Brownian modes (Part I Proposition S3.9) and
```math
z_n(t):=\sqrt2\Big(\beta_n(t)-\lambda_n\int_0^te^{-\lambda_n(t-s)}\beta_n(s)\,\mathrm ds\Big)\qquad(t\ge0)
```
the Ornstein–Uhlenbeck modes. Then:
(a) for $`N\gt 0`$, $`B^{(N)}:=(\beta_n)_{n\in\mathcal I_N}`$ is a standard Brownian motion on $`E_N`$ (SF-D), $`\mathcal G`$-measurable as a
$`C([0,\infty);E_N)`$-valued map;
(b) for every $`\omega`$ and $`n`$, $`z_n`$ is continuous, $`z_n(0)=0`$, and $`z_n(t)=\sqrt2\beta_n(t)-\lambda_n\int_0^tz_n(s)\,\mathrm ds`$;
(c) for every $`t\ge0`$ the real random variables $`\mathrm{Re}z_n(t),\mathrm{Im}z_n(t)`$ ($`n\in\mathbb Z_L`$) are independent
centred Gaussians, each of variance $`\mathfrak s_n(t):=(1-e^{-2\lambda_nt})/\lambda_n`$;
(d) (normalization) $`e^{-2\lambda_nt}\lambda_n^{-1}+\mathfrak s_n(t)=\lambda_n^{-1}`$ and $`\mathfrak s_n(t)\uparrow\lambda_n^{-1}`$, the variance of
$`\mathrm{Re}\widehat\varphi(n)`$ and of $`\mathrm{Im}\widehat\varphi(n)`$ under $`\mathfrak g_L`$; equivalently
$`\mathbb E|z_n(t)|^2\uparrow2/\lambda_n=\mathbb E|g_n|^2/\langle n\rangle^2`$ with $`\mathbb E|g_n|^2=2`$ (tex L72–76; Part I Proposition S3.9(c)). The
stationary law of each OU mode is the $`\mathfrak g_L`$-law of the corresponding Fourier coefficient.

*Proof.* (a) The coordinates of $`B^{(N)}`$ in the basis $`\{\delta_n,i\delta_n\}`$ are $`\mathrm{Re}\beta_n,\mathrm{Im}\beta_n`$, which by
[R2] are jointly centred Gaussian with covariance $`\delta(s\wedge t)`$, continuous and $`0`$ at $`t=0`$ for every $`\omega`$; for
$`u=\sum_n(u^1_n\delta_n+u^2_ni\delta_n)`$, $`\langle B^{(N)},u\rangle=\sum_n(u^1_n\mathrm{Re}\beta_n+u^2_n\mathrm{Im}\beta_n)`$, which is SF-D.
Measurability: evaluations are $`\mathcal G`$-measurable, and they generate the Borel $`\sigma`$-algebra of path space (SF-D).
(b) $`y(t):=\int_0^te^{-\lambda(t-s)}\beta(s)\,\mathrm ds=e^{-\lambda t}\int_0^te^{\lambda s}\beta(s)\,\mathrm ds`$ is $`C^1`$ with
$`y'=\beta-\lambda y`$, $`y(0)=0`$; so $`z=\sqrt2(\beta-\lambda y)=\sqrt2y'`$, $`\int_0^tz=\sqrt2y(t)`$, and
$`\sqrt2\beta(t)-\lambda\int_0^tz=\sqrt2(\beta-\lambda y)(t)=z(t)`$.
(c) Let $`t\gt 0`$ ($`t=0`$ is trivial) and $`J\subset\mathbb Z_L`$ finite. For $`n\in J`$, $`i\in\{1,2\}`$ let $`X_{n,i}`$ be $`\mathrm{Re}\beta_n`$,
$`\mathrm{Im}\beta_n`$, $`\epsilon_n(s):=e^{-\lambda_n(t-s)}`$, $`Y_{n,i}:=X_{n,i}(t)-\lambda_n\int_0^t\epsilon_nX_{n,i}`$ (so
$`z_n(t)=\sqrt2(Y_{n,1}+iY_{n,2})`$), and, for $`j\ge1`$, $`Y^{(j)}_{n,i}:=X_{n,i}(t)-\lambda_n\frac tj\sum_{l\lt j}\epsilon_n(s_l)X_{n,i}(s_l)`$,
$`s_l:=lt/j`$. For every $`\omega`$, $`Y^{(j)}\to Y`$ as $`j\to\infty`$ (Riemann sums of continuous functions). Each $`Y^{(j)}`$ is a
linear image of finitely many values of the jointly Gaussian family [R2], hence centred Gaussian (SF-B), with
covariance matrix $`C^{(j)}`$ that is diagonal ([R2]: different $`(n,i)`$ are uncorrelated) and has entries
$`t-2\lambda_n\frac tj\sum_l\epsilon_n(s_l)s_l+\lambda_n^2\frac{t^2}{j^2}\sum_{l,l'}\epsilon_n(s_l)\epsilon_n(s_{l'})(s_l\wedge s_{l'})`$; these are Riemann sums of
continuous functions on $`[0,t]`$ and $`[0,t]^2`$, converging to
$`\mathfrak v_n:=t-2\lambda_n\int_0^t\epsilon_n(s)s\,\mathrm ds+\lambda_n^2\iint_{[0,t]^2}\epsilon_n(s)\epsilon_n(s')(s\wedge s')\,\mathrm ds\,\mathrm ds'`$. By
bounded convergence, for $`y\in\mathbb R^{J\times2}`$, $`\mathbb Ee^{i\langle y,Y\rangle}=\lim_j e^{-\langle y,C^{(j)}y\rangle/2}=\exp(-\frac12\sum_{n,i}\mathfrak v_ny_{n,i}^2)`$,
so by SF-B the $`Y_{n,i}`$ are independent $`N(0,\mathfrak v_n)`$. *Evaluation.* For $`s,s'\in[0,t]`$,
$`s\wedge s'=\int_0^t\mathbf 1_{r\lt s}\mathbf 1_{r\lt s'}\,\mathrm dr`$ and $`s=\int_0^t\mathbf1_{r\lt s}\mathrm dr`$; with
$`I_n(r):=\int_r^t\epsilon_n=(1-e^{-\lambda_n(t-r)})/\lambda_n`$, Fubini gives
$`\mathfrak v_n=\int_0^t\big(1-2\lambda_nI_n(r)+\lambda_n^2I_n(r)^2\big)\mathrm dr=\int_0^t(1-\lambda_nI_n(r))^2\,\mathrm dr=\int_0^te^{-2\lambda_n(t-r)}\,\mathrm dr=\frac{1-e^{-2\lambda_nt}}{2\lambda_n}`$.
Hence $`\mathrm{Re}z_n(t)=\sqrt2Y_{n,1}`$ and $`\mathrm{Im}z_n(t)=\sqrt2Y_{n,2}`$ have variance $`2\mathfrak v_n=\mathfrak s_n(t)`$.
(d) Arithmetic, and (G): $`g_n=\langle n\rangle\widehat\varphi(n)`$ is a standard complex Gaussian under $`\mathfrak g_L`$. $`\square`$

**Lemma S8.5 (the Galerkin stochastic heat equation).** Assume [R2]. Fix $`N\gt 0`$, $`\omega\in\Omega`$ and $`a_0\in E_N`$; let
$`a:=\mathrm{Lan}_N(a_0,\sqrt2B^{(N)}(\omega))`$, where $`\mathrm{Lan}_N:=\mathrm{Lan}_{U_N}`$ is the solution map of (7.1) for $`U=U_N`$
(Lemma S7.6, admissible by Lemma S8.2), and $`\psi_N(t):=(a(t))^\vee\in\Pi_NC_{{\rm per},L}`$. Then:
(a) for all $`t\ge0`$ and $`n\in\mathcal I_N`$,
```math
a_n(t)=a_{0,n}+\sqrt2\beta_n(t)-\int_0^t\big[\lambda_na_n(s)+\widehat{F(\psi_N(s))}(n)\big]\,\mathrm ds ; \tag{8.2}
```
(b) if moreover $`\omega\in\Omega_0`$ ([R3]), then $`v_N(t):=\big(a(t)-(z_n(t))_{n\in\mathcal I_N}\big)^\vee`$ is $`C^1`$ in $`t`$, satisfies
```math
\partial_tv_N=(\partial_x^2-1)v_N-\Pi_NF\big(v_N+\Pi_Nz_L(t)\big),\qquad v_N(0)=\check a_0,
```
and $`\psi_N=v_N+\Pi_Nz_L`$; equivalently ([R4]) $`v_N(t)=S(t)v_N(0)-\mathcal D_1[\Pi_NF\circ\psi_N](t)`$.

So $`\psi_N`$ is the Galerkin approximation of (measure:eq-psiL) with $`\beta=0`$ (tex L518–525): nonlinearity
$`\Pi_NF`$, noise projected onto the modes $`\mathcal I_N`$ (its Fourier modes, integrated in time, are the $`\sqrt2\beta_n`$,
$`n\in\mathcal I_N`$), linear object $`\Pi_Nz_L`$ (the projection of (measure:eq-linear-L)), and $`v_N`$ is the Galerkin
analogue of Part I's remainder $`v=\psi-z_L`$; and it is the equation of §7 for $`U_N`$ in Fourier coordinates.

*Proof.* (a) is (7.1) in coordinates, with $`\nabla U_N`$ from Lemma S8.2(a). (b) By Lemma S8.4(b) and (8.2), the
coefficients $`b_n:=a_n-z_n`$ satisfy $`b_n(t)=a_{0,n}-\int_0^t[\lambda_nb_n+\widehat{F(\psi_N)}(n)]\,\mathrm ds`$ with continuous
integrand, so $`b\in C^1`$ and $`b_n'=-\lambda_nb_n-\widehat{F(\psi_N)}(n)`$. Since $`(\partial_x^2-1)e_n=-\lambda_ne_n`$ and
$`\Pi_Nf=\sum_{n\in\mathcal I_N}\widehat f(n)e_n`$, this is the stated equation for $`v_N=\sum_nb_ne_n`$. By [R3],
$`\sum_{n\in\mathcal I_N}z_n(t)e_n=\Pi_Nz_L(t)`$, so $`\psi_N=v_N+\Pi_Nz_L`$. The Duhamel form is variation of constants for
$`b_n`$, with $`S(t)e_n=e^{-t\lambda_n}e_n`$ ([R4]). $`\square`$

**Theorem S8.6 (Galerkin invariance).** Fix $`N\gt 0`$. Let $`(\tilde\Omega,\tilde{\mathcal F},Q)`$ carry a random $`a_0\in E_N`$ with
law $`\nu_N`$ and a standard Brownian motion $`\tilde B`$ on $`E_N`$ independent of $`a_0`$. Then
$`a(t):=\mathrm{Lan}_N(a_0,\sqrt2\tilde B)(t)`$ has law $`\nu_N`$ for every $`t\ge0`$.

*Proof.* Lemma S8.2 verifies (U1)–(U4) for $`U_N`$; apply Theorem S7.9. $`\square`$

**Corollary S8.7 (the weighted identity on the common Gaussian field).** Assume [R1], [R2]. Let
$`\bar\Omega:=\Omega\times C(\mathbb R;\mathbb C)`$, $`\bar{\mathcal F}:=\mathcal F\otimes\mathcal B(C(\mathbb R;\mathbb C))`$,
$`\bar{\mathbb P}:=\mathbb P\otimes\mathfrak g_L`$, and $`\Phi(\omega,\varphi_0):=\varphi_0`$; all Part I objects are lifted to $`\bar\Omega`$
through the first coordinate (so $`\Phi\sim\mathfrak g_L`$ is independent of $`\mathcal G`$). For $`N\gt 0`$ define, for *every*
$`\bar\omega\in\bar\Omega`$, $`a_0:=(\widehat\Phi(n))_{n\in\mathcal I_N}`$, $`a:=\mathrm{Lan}_N(a_0,\sqrt2B^{(N)})`$ and $`\psi_N(t):=(a(t))^\vee`$. Then
for every $`t\ge0`$ and every bounded Borel $`\upsilon:E_N\to\mathbb R`$,
```math
\mathbb E_{\bar{\mathbb P}}\big[\varsigma_N(\Phi)\,\upsilon(a(t))\big]=\mathbb E_{\bar{\mathbb P}}\big[\varsigma_N(\Phi)\,\upsilon(a_0)\big]=\int\upsilon\,\mathrm d\nu_N ,
```
and for every bounded Borel $`\mathfrak h:C(\mathbb R;\mathbb C)\to\mathbb R`$,
$`\mathbb E_{\bar{\mathbb P}}[\varsigma_N(\Phi)\mathfrak h(\psi_N(t))]=\int\mathfrak h(\Pi_N\varphi_0)\,\mu_{L,N}(\mathrm d\varphi_0)`$.

*Proof.* $`\bar{\mathbb P}_N:=\varsigma_N(\Phi)\,\bar{\mathbb P}`$ is a probability measure ($`\int\varsigma_N\,\mathrm d\mathfrak g_L=1`$). For bounded
Borel $`\upsilon_1`$ on $`E_N`$ and $`\upsilon_2`$ on $`C([0,\infty);E_N)`$, Fubini and Lemma S8.3(b) give
$`\mathbb E_{\bar{\mathbb P}_N}[\upsilon_1(a_0)\upsilon_2(B^{(N)})]=\int\varsigma_N\upsilon_1(a_0)\,\mathrm d\mathfrak g_L\cdot\mathbb E_{\mathbb P}\upsilon_2(B^{(N)})=\int\upsilon_1\,\mathrm d\nu_N\cdot\mathbb E_{\mathbb P}\upsilon_2(B^{(N)})`$
(both $`\varsigma_N(\Phi)`$ and $`a_0`$ depend only on $`\varphi_0`$, and $`B^{(N)}`$ only on $`\omega`$). Rectangles form a $`\pi`$-system
generating the product $`\sigma`$-algebra, so under $`\bar{\mathbb P}_N`$, $`a_0\sim\nu_N`$, $`B^{(N)}`$ has its $`\mathbb P`$-law (a standard
Brownian motion on $`E_N`$, Lemma S8.4(a); by SF-D a property of the law together with the sure path properties,
which do not depend on the measure), and they are independent. Theorem S8.6 on $`(\bar\Omega,\bar{\mathbb P}_N)`$ gives
$`\mathrm{Law}_{\bar{\mathbb P}_N}a(t)=\nu_N=\mathrm{Law}_{\bar{\mathbb P}_N}a_0`$, which is the first claim ($`a(t)`$ is measurable by
Lemma S7.6). For the second take $`\upsilon:=\mathfrak h\circ(\cdot)^\vee`$ and use $`\Pi_N\Phi=\check a_0`$ and $`\varsigma_N\,\mathfrak g_L=\mu_{L,N}`$. $`\square`$

In words: under the tilted law $`\mathsf Z_N^{-1}e^{-V(\Pi_Ng)}\,\mathfrak g_L(\mathrm dg)`$ of the common Gaussian field, the
Galerkin dynamics started from $`\Pi_Ng`$ and driven by the Part I noise keeps the law $`(\Pi_N)_*\mu_{L,N}`$ at every
time. ($`\mu_{L,N}`$ itself is not invariant under $`g\mapsto\psi_N(t)`$: the image lives on $`\Pi_NC_{{\rm per},L}`$, PF Lemma 7.4.)

---

## 9. The limit $`N\to\infty`$ at fixed $`L`$, and Theorem S9

**Setting of §9.** The Part I objects live on $`(\Omega,\mathcal F,\mathbb P)`$ with the noise $`\sigma`$-algebra $`\mathcal G`$, the
linear object $`z_L`$ ([R3]; $`z_L(\omega)\in \mathcal Z_L`$ for every $`\omega`$) and the full-measure event $`\Omega_0\in\mathcal G`$ of [R3]. The
continuum solution map is the extended map of [R5]:
```math
\Psi(\varphi_0,\omega):=\Psi_L(\varphi_0,z_L(\omega))\quad(\varphi_0\in C_{{\rm per},L}),\qquad\Psi(\varphi_0,\omega)(t,x):=\varphi_0(x)\quad(\varphi_0\notin C_{{\rm per},L}),
```
(the constant path off $`C_{{\rm per},L}`$, matching the convention $`P^L_t(\varphi_0,\cdot)=\delta_{\varphi_0}`$ of Part I Proposition
S6.3). As in Corollary S8.7, $`\bar\Omega=\Omega\times C(\mathbb R;\mathbb C)`$, $`\bar{\mathbb P}=\mathbb P\otimes\mathfrak g_L`$,
$`\Phi(\omega,\varphi_0)=\varphi_0`$. For *every* $`\bar\omega=(\omega,\varphi_0)\in\bar\Omega`$ put
```math
\psi:=\Psi(\varphi_0,\omega),\qquad a:=\mathrm{Lan}_N(a_0(\varphi_0),\sqrt2B^{(N)}(\omega)),\quad a_0(\varphi_0)=(\widehat{\varphi_0}(n))_{n\in\mathcal I_N},\qquad\psi_N(t):=(a(t))^\vee
```
(continuum solution; Galerkin solution of Lemma S8.5 started from $`\Pi_N\varphi_0`$ and driven by the *same* Brownian
modes). These are literally the maps of Corollary S8.7 and of Theorem S9 below; nothing is redefined on a null set,
so no almost-sure identification between different versions is needed. For $`\varphi_0\in C_{{\rm per},L}`$ put
```math
\ell(t):=S(t)\varphi_0+z_L(\omega,t),\qquad I_\psi(t):=\mathcal D_1[F\circ\psi](t),\qquad\text{so that }\psi=\ell-I_\psi\ \text{([R5](ii))},
```
(linear part, Duhamel part), and $`\ell:=I_\psi:=0`$ for $`\varphi_0\notin C_{{\rm per},L}`$; finally $`Y^\ell_N(t):=\Pi_N\ell(t)-\ell(t)`$. The only
statements that hold merely on the event $`\Omega_0\times C_{{\rm per},L}`$ (of $`\bar{\mathbb P}`$-measure $`1`$) are those that use the
OU identity of [R3]; this is said each time.

**Lemma S9.1 (the linear part has law $`\mathfrak g_L`$).** (a) For every $`\omega`$ and $`\varphi_0\in C_{{\rm per},L}`$,
$`\ell\in C([0,\infty)\times\mathbb R;\mathbb C)`$, $`\ell(t)\in C_{{\rm per},L}`$ and $`\ell(0)=\varphi_0`$; on $`\Omega_0\times C_{{\rm per},L}`$,
$`\widehat{\ell(t)}(n)=e^{-\lambda_nt}\widehat{\varphi_0}(n)+z_n(t)`$ for all $`t,n`$. The map $`(\bar\omega,t,x)\mapsto\ell(t)(x)`$ is
$`\bar{\mathcal F}\otimes\mathcal B([0,\infty)\times\mathbb R)`$-measurable, and $`\bar\omega\mapsto\ell(t)\in C(\mathbb R;\mathbb C)`$ is measurable for each $`t`$.
(b) For every $`t\ge0`$: $`\mathrm{Law}_{\bar{\mathbb P}}\ell(t)=\mathfrak g_L`$.
(c) For every dyadic $`N`$, $`t\ge0`$ and $`x\in\mathbb R`$:
$`\ \mathbb E_{\bar{\mathbb P}}|Y^\ell_N(t)(x)|^{2p}\le C_p'\,\sigma_N^{2p}`$, with $`C_p':=2^pc^{\rm G}_{2p}`$ (SF-C).

*Proof.* (a) Continuity, periodicity and $`\ell(0)=\varphi_0`$: [R4] for $`S(t)\varphi_0`$, [R3] for $`z_L`$; coefficients: [R4]
(multiplier) and the OU identity of [R3]. For fixed $`(t,x)`$: $`\omega\mapsto z_L(\omega,t,x)`$ is $`\mathcal G`$-measurable ([R3]), and
$`\varphi_0\mapsto(S(t)\varphi_0)(x)`$ is continuous on $`C_{{\rm per},L}`$, because $`S(t)`$ is linear with
$`\|S(t)f\|_\infty\le\|f\|_\infty`$ ([R4]), hence $`1`$-Lipschitz for the sup norm, which induces the topology of $`C_{{\rm per},L}`$, and
evaluation at $`x`$ is continuous; $`C_{{\rm per},L}`$ is closed, so the extension by $`0`$ is Borel. Carathéodory (SF-E) gives
joint measurability, and PF SF9 the measurability of $`\bar\omega\mapsto\ell(t)`$.
(b) Under $`\bar{\mathbb P}`$ the families $`(\widehat\Phi(n))_{n\in\mathbb Z_L}`$ (functions of $`\varphi_0`$) and $`(z_n(t))_{n\in\mathbb Z_L}`$
(functions of $`\omega`$) are independent. Within the first family the $`\mathrm{Re}\widehat\Phi(n),\mathrm{Im}\widehat\Phi(n)`$ are
independent $`N(0,\lambda_n^{-1})`$ by (G); within the second the $`\mathrm{Re}z_n(t),\mathrm{Im}z_n(t)`$ are independent
$`N(0,\mathfrak s_n(t))`$ by Lemma S8.4(c). Hence, by (a) (on the full-measure event $`\Omega_0\times C_{{\rm per},L}`$), for finite
$`J\subset\mathbb Z_L`$ the $`2|J|`$ real variables $`\mathrm{Re}\widehat{\ell(t)}(n),\mathrm{Im}\widehat{\ell(t)}(n)`$, $`n\in J`$, are independent
(functions of disjoint independent pairs), each centred Gaussian with variance $`e^{-2\lambda_nt}\lambda_n^{-1}+\mathfrak s_n(t)=\lambda_n^{-1}`$
(Lemma S8.4(d)). So $`(\langle n\rangle\widehat{\ell(t)}(n))_{n\in\mathbb Z_L}`$ has the finite-dimensional marginals of
$`\bigotimes_n\texttt{stdComplexGaussian}`$, hence that law (PF SF8), which is the law of the same vector under
$`\mathfrak g_L`$ ((G); Lean `map_scaledCoeffVec_gff`). Rescaling each coordinate by $`\langle n\rangle^{-1}`$ is a homeomorphism
of $`\mathbb C^{\mathbb Z_L}`$, so the laws of the coefficient vectors agree; both $`\mathrm{Law}\ell(t)`$ and $`\mathfrak g_L`$ are
concentrated on $`C_{{\rm per},L}`$, and PF Lemma 12.1 (Lean `eq_of_map_coeffVec_eq`) gives equality.
(c) $`\varphi_0\mapsto\varphi_0(x)-\Pi_N\varphi_0(x)`$ is continuous on $`C(\mathbb R;\mathbb C)`$, so by (b),
$`\mathbb E_{\bar{\mathbb P}}|Y^\ell_N(t)(x)|^{2p}=\int|\Pi_N\varphi_0(x)-\varphi_0(x)|^{2p}\,\mathfrak g_L(\mathrm d\varphi_0)`$. For dyadic $`N'\gt N`$,
$`(\Pi_{N'}-\Pi_N)\varphi_0(x)=\sum_{n\in\mathcal I_{N'}\setminus\mathcal I_N}g_n\langle n\rangle^{-1}e_n(x)`$; by PF SF6(b) its real and imaginary parts
are centred Gaussians of variance $`\sum_{n\in\mathcal I_{N'}\setminus\mathcal I_N}\lambda_n^{-1}|e_n(x)|^2\le\sigma_N^2`$, so by SF-C ($`2p\ge2`$)
$`\int|(\Pi_{N'}-\Pi_N)\varphi_0(x)|^{2p}\,\mathrm d\mathfrak g_L\le C_p'\sigma_N^{2p}`$. By PF Lemma 7.2, $`\Pi_{N'}\varphi_0(x)\to\varphi_0(x)`$ for
$`\mathfrak g_L`$-a.e. $`\varphi_0`$ as $`N'\to\infty`$ (dyadic); Fatou (SF-E) gives the claim. $`\square`$

Part (b) is the $`F=0`$ case of Theorem S9 (invariance of $`\mathfrak g_L`$ under the linear equation), proved directly
from the OU variances; it is the only probabilistic input about the high modes.

**Lemma S9.2 (Fourier coefficients of the continuum solution).** Let $`\omega\in\Omega`$, $`\varphi_0\in C_{{\rm per},L}`$,
$`\psi=\Psi(\varphi_0,\omega)`$, $`T\gt 0`$ (so $`\|\psi\|_T\lt \infty`$), and $`c_n(s):=\widehat{F(\psi(s))}(n)`$. For $`t\in[0,T]`$ and $`n\in\mathbb Z_L`$:
(a) $`c_n`$ is continuous on $`[0,T]`$ and $`|c_n|\le(2\pi L)^{1/2}\|\psi\|_T^p`$;
(b) $`I_\psi(t)\in C_{{\rm per},L}`$, $`\widehat{I_\psi(t)}(n)=\int_0^te^{-\lambda_n(t-s)}c_n(s)\,\mathrm ds`$, and $`|\widehat{I_\psi(t)}(n)|\le(2\pi L)^{1/2}\|\psi\|_T^p\lambda_n^{-1}`$;
(c) $`\|I_\psi(t)-\Pi_N I_\psi(t)\|_\infty\le\delta_N\|\psi\|_T^p`$ for every $`N\gt 0`$;
(d) if $`\omega\in\Omega_0`$: $`\widehat{\psi(t)}(n)=\widehat{\varphi_0}(n)+\sqrt2\beta_n(t)-\int_0^t\big[\lambda_n\widehat{\psi(s)}(n)+c_n(s)\big]\,\mathrm ds`$.

*Proof.* (a) $`\psi`$ is uniformly continuous on $`[0,T]\times[-\pi L,\pi L]`$ and periodic, so $`s\mapsto F(\psi(s))`$ is
continuous into $`C_{{\rm per},L}`$ with the sup norm; $`|\widehat f(n)|\le\int_{-\pi L}^{\pi L}|f||e_n|\le(2\pi L)^{1/2}\|f\|_\infty`$ and
$`|F(\psi)|\le\|\psi\|_T^p`$. (b) By [R5](ii), $`I_\psi(t)(x)=\int_0^t(S(t-s)F(\psi(s)))(x)\,\mathrm ds`$ with an integrand that is
continuous on $`[0,t]\times\mathbb R`$ and bounded by $`\|\psi\|_T^p`$ ([R4] contraction), and $`I_\psi(t)=\ell(t)-\psi(t)\in C_{{\rm per},L}`$. Fubini
and the multiplier property ([R4]) give
$`\widehat{I_\psi(t)}(n)=\int_0^t\widehat{S(t-s)F(\psi(s))}(n)\,\mathrm ds=\int_0^te^{-\lambda_n(t-s)}c_n(s)\,\mathrm ds`$; the bound follows from (a) and
$`\int_0^te^{-\lambda_n(t-s)}\mathrm ds\le\lambda_n^{-1}`$. (c) By (b), $`\sum_n|\widehat{I_\psi(t)}(n)|\,\|e_n\|_\infty\le\|\psi\|_T^p\sum_n\lambda_n^{-1}\lt \infty`$, so
$`\sum_n\widehat{I_\psi(t)}(n)e_n`$ converges absolutely and uniformly to a function in $`C_{{\rm per},L}`$ with the coefficients of
$`I_\psi(t)`$, which is $`I_\psi(t)`$ (Part I SF1). Hence $`I_\psi(t)-\Pi_N I_\psi(t)=\sum_{n\notin\mathcal I_N}\widehat{I_\psi(t)}(n)e_n`$, of sup norm
at most $`\sum_{n\notin\mathcal I_N}\|\psi\|_T^p\lambda_n^{-1}=\delta_N\|\psi\|_T^p`$. (d) By [R4], (b) and the OU identity of [R3],
$`\widehat{\psi(t)}(n)=y(t)+z_n(t)`$ with $`y(t):=e^{-\lambda_nt}\widehat{\varphi_0}(n)-\int_0^te^{-\lambda_n(t-s)}c_n(s)\,\mathrm ds`$. By (a), $`y\in C^1`$ with
$`y'=-\lambda_ny-c_n`$, so $`y(t)=\widehat{\varphi_0}(n)-\int_0^t(\lambda_ny+c_n)`$; add Lemma S8.4(b),
$`z_n(t)=\sqrt2\beta_n(t)-\lambda_n\int_0^tz_n`$. $`\square`$

**Lemma S9.3 (deterministic comparison through monotonicity).** Let $`\omega\in\Omega_0`$, $`\varphi_0\in C_{{\rm per},L}`$, $`N\gt 0`$,
$`\psi`$, $`a`$, $`\psi_N`$ as in the setting, and $`\delta a(t):=a(t)-(\widehat{\psi(t)}(n))_{n\in\mathcal I_N}\in E_N`$. Then
$`\delta a\in C^1([0,\infty);E_N)`$, $`\delta a(0)=0`$, $`\psi_N(t)=(\delta a(t))^\vee+\Pi_N\psi(t)`$, and for all $`t\ge0`$
```math
|\delta a(t)|\le\int_0^t\big\|F(\Pi_N\psi(s))-F(\psi(s))\big\|_{L^2}\,\mathrm ds .
```
In particular $`|\widehat{\psi_N(t)}(n)-\widehat{\psi(t)}(n)|\le|\delta a(t)|`$ for $`n\in\mathcal I_N`$.

*Proof.* Subtract Lemma S9.2(d) from (8.2). The Brownian terms cancel (both equations are driven by the same
$`\beta_n`$, $`n\in\mathcal I_N`$: this is why the Galerkin noise is the projection of the continuum noise), and
$`a_{0,n}=\widehat{\varphi_0}(n)`$, so for $`n\in\mathcal I_N`$
```math
\delta a_n(t)=-\int_0^t\big[\lambda_n\delta a_n(s)+\widehat{F(\psi_N(s))-F(\psi(s))}(n)\big]\,\mathrm ds .
```
The integrand is continuous ($`a`$ is continuous, $`\psi_N(s)=(a(s))^\vee`$ is continuous in $`s`$ into $`C_{{\rm per},L}`$, and Lemma
S9.2(a)), so $`\delta a\in C^1`$, $`\delta a(0)=0`$. Since $`\Pi_N\psi(t)=\big((\widehat{\psi(t)}(n))_{n\in\mathcal I_N}\big)^\vee`$, $`\psi_N=(\delta a)^\vee+\Pi_N\psi`$.
By (8.1), writing $`\delta\check a:=(\delta a)^\vee`$,
```math
\langle\delta a,\delta a'\rangle=-\sum_{n\in\mathcal I_N}\lambda_n|\delta a_n|^2-\mathrm{Re}\!\int\!\big(F(\delta\check a+\Pi_N\psi)-F(\Pi_N\psi)\big)\overline{\delta\check a}\,\mathrm dx-\mathrm{Re}\!\int\!\big(F(\Pi_N\psi)-F(\psi)\big)\overline{\delta\check a}\,\mathrm dx .
```
The first term is $`\le0`$; the second is $`\le0`$ pointwise by Lemma S8.1(c) (with $`z=\delta\check a+\Pi_N\psi`$ and
$`w=\Pi_N\psi`$); the third is at most $`\|F(\Pi_N\psi)-F(\psi)\|_{L^2}\|\delta\check a\|_{L^2}=\|F(\Pi_N\psi)-F(\psi)\|_{L^2}|\delta a|`$. Lemma
S7.1 (one piece, $`c=0`$, $`\varpi(s)=\|F(\Pi_N\psi(s))-F(\psi(s))\|_{L^2}`$, continuous in $`s`$) gives the bound. Finally
$`\widehat{\psi_N(t)}(n)=a_n(t)`$ for $`n\in\mathcal I_N`$. $`\square`$

No maximum principle for $`\Pi_NF`$ and no $`L^\infty`$ bound on $`\psi_N`$ (uniform in $`N`$ or not) is used: the
monotone part of the nonlinearity is dropped, and only the fixed continuum solution $`\psi`$ enters the error.

**Lemma S9.4 (the high-mode nonlinear error).** In the situation of Lemma S9.2, for $`N\gt 0`$ and $`t\in[0,T]`$,
```math
\big\|F(\Pi_N\psi(t))-F(\psi(t))\big\|_{L^2}\le C_{p,L}(1+\|\psi\|_T)^{p^2}\Big[\|Y^\ell_N(t)\|_{L^{2p}}+\|Y^\ell_N(t)\|_{L^{2p}}^p+\delta_N+\delta_N^p\Big],
```
with $`C_{p,L}:=2^{p-1}p\,c_p(1+2\pi L)`$, $`c_p:=\max\{1,2^{p-2}\}`$.

*Proof.* $`Y:=\Pi_N\psi(t)-\psi(t)=Y^\ell_N(t)-Y^{I}`$ with $`Y^{I}:=\Pi_N I_\psi(t)-I_\psi(t)`$, $`|Y^{I}|\le\delta_N\|\psi\|_T^p`$
(Lemma S9.2(c); $`\psi=\ell-I_\psi`$ and $`\Pi_N`$ is linear). Pointwise, by Lemma S8.1(b) with
$`\max(|\psi|,|\psi+Y|)\le\|\psi\|_T+|Y|`$ and $`(a'+b')^{p-1}\le c_p(a'^{\,p-1}+b'^{\,p-1})`$:
$`|F(\psi+Y)-F(\psi)|\le p(\|\psi\|_T+|Y|)^{p-1}|Y|\le pc_p(\|\psi\|_T^{p-1}|Y|+|Y|^p)`$, so
$`\|F(\Pi_N\psi)-F(\psi)\|_{L^2}\le pc_p(\|\psi\|_T^{p-1}\|Y\|_{L^2}+\|Y\|_{L^{2p}}^p)`$. By Hölder on $`(-\pi L,\pi L)`$ and
$`(2\pi L)^\theta\le1+2\pi L`$ for $`\theta\in[0,1]`$: $`\|Y\|_{L^2}\le(1+2\pi L)(\|Y^\ell_N\|_{L^{2p}}+\delta_N\|\psi\|_T^p)`$ and
$`\|Y\|^p_{L^{2p}}\le2^{p-1}(\|Y^\ell_N\|^p_{L^{2p}}+(1+2\pi L)\delta_N^p\|\psi\|_T^{p^2})`$. Collect, using
$`\|\psi\|_T^{p-1},\|\psi\|_T^{2p-1},\|\psi\|_T^{p^2}\le(1+\|\psi\|_T)^{p^2}`$ ($`p^2\ge2p-1`$). $`\square`$

**Proposition S9.5 (convergence of the Galerkin coefficients).** For every $`t\ge0`$ and $`n\in\mathbb Z_L`$,
$`\widehat{\psi_N(t)}(n)\to\widehat{\psi(t)}(n)`$ in $`\bar{\mathbb P}`$-probability as $`N\to\infty`$ along dyadic $`N`$. Quantitatively, with
$`T:=t\gt 0`$, for dyadic $`N`$ with $`n\in\mathcal I_N`$, on $`\Omega_0\times C_{{\rm per},L}`$,
```math
|\widehat{\psi_N(t)}(n)-\widehat{\psi(t)}(n)|\le C_{p,L}(1+\|\psi\|_T)^{p^2}\Sigma_N,\qquad
\Sigma_N:=\int_0^T\big(\|Y^\ell_N(s)\|_{L^{2p}}+\|Y^\ell_N(s)\|^p_{L^{2p}}\big)\mathrm ds+T(\delta_N+\delta_N^p),
```
```math
\mathbb E_{\bar{\mathbb P}}\Sigma_N\le T\Big[(2\pi LC_p')^{\frac1{2p}}\sigma_N+(2\pi LC_p')^{\frac12}\sigma_N^p+\delta_N+\delta_N^p\Big]\longrightarrow0 .
```

*Proof.* For $`t=0`$ both coefficients equal $`\widehat{\varphi_0}(n)`$ once $`n\in\mathcal I_N`$; let $`t\gt 0`$. The pointwise bound is Lemma
S9.3 combined with Lemma S9.4 integrated over $`[0,t]`$. $`\|\psi\|_T`$ is a random variable (the supremum over rational
points of the jointly measurable continuous field $`\psi`$, [R5]; $`[0,\infty]`$-valued) and finite on $`\Omega\times C_{{\rm per},L}`$; $`\Sigma_N`$ is measurable by Lemma
S9.1(a) and Tonelli. By Tonelli and Lemma S9.1(c),
$`\mathbb E\int_0^T\|Y^\ell_N(s)\|^{2p}_{L^{2p}}\mathrm ds=\int_0^T\int_{-\pi L}^{\pi L}\mathbb E|Y^\ell_N(s)(x)|^{2p}\,\mathrm dx\,\mathrm ds\le2\pi LTC_p'\sigma_N^{2p}`$, and for
$`q\in\{1,p\}\subseteq[1,2p]`$ Hölder on $`\bar\Omega\times[0,T]`$ (total mass $`T`$) gives
$`\mathbb E\int_0^T\|Y^\ell_N\|^q_{L^{2p}}\le T^{1-\frac q{2p}}(2\pi LTC_p'\sigma_N^{2p})^{\frac q{2p}}=T(2\pi LC_p')^{\frac q{2p}}\sigma_N^q`$. Hence the bound on
$`\mathbb E\Sigma_N`$, which tends to $`0`$ because $`\sigma_N,\delta_N\to0`$. For $`\varepsilon,c_*\gt 0`$,
$`\bar{\mathbb P}(|\widehat{\psi_N(t)}(n)-\widehat{\psi(t)}(n)|\gt \varepsilon)\le\bar{\mathbb P}((1+\|\psi\|_T)^{p^2}\gt c_*)+C_{p,L}c_*\,\mathbb E\Sigma_N/\varepsilon`$; let
$`N\to\infty`$, then $`c_*\to\infty`$. $`\square`$

**Theorem S9 (invariance of the Gibbs measure under the $`\beta=0`$ stochastic heat flow).** Assume [R1]–[R5].
For $`t\ge0`$, $`\varphi_0\in C(\mathbb R;\mathbb C)`$ and Borel $`A\subseteq C(\mathbb R;\mathbb C)`$ let
```math
P^L_t(\varphi_0,A):=\mathbb P\big(\Psi(\varphi_0,\cdot)(t)\in A\big)
```
(so $`P^L_t(\varphi_0,\cdot)=\delta_{\varphi_0}`$ for $`\varphi_0\notin C_{{\rm per},L}`$). Then $`P^L_t`$ is a Markov kernel on $`C(\mathbb R;\mathbb C)`$; it is
the kernel $`P^L_t`$ of Part I, Proposition S6.3 (for $`\varphi_0\in C_{{\rm per},L}`$,
$`\mathbb P(\Psi_L(\varphi_0,z_L)(t)\in A)=\mathfrak z_L(\{z\in \mathcal Z_L:\Psi_L(\varphi_0,z)(t)\in A\})`$ because $`\mathfrak z_L`$ is the law of $`z_L`$; Part I
Proposition S6.3(e)); and, for every $`t\ge0`$,
```math
\mu_LP^L_t=\mu_L,\qquad\text{i.e.}\qquad\int P^L_t(\varphi_0,A)\,\mu_L(\mathrm d\varphi_0)=\mu_L(A)\quad\text{for all Borel }A .
```
(If $`P^L_t`$ is regarded as a kernel on $`C_{{\rm per},L}`$ only, the statement is the same: $`\mu_L(C_{{\rm per},L})=1`$ and
$`P^L_t(\varphi_0,C_{{\rm per},L})=1`$ for $`\varphi_0\in C_{{\rm per},L}`$.)

*Proof.* *Step 0 (kernel).* By [R5](i), $`(\varphi_0,\omega)\mapsto\Psi(\varphi_0,\omega)`$ is $`\mathcal B(C(\mathbb R;\mathbb C))\otimes\mathcal G`$-measurable, and
$`w\mapsto w(t,\cdot)`$ is continuous from $`C([0,\infty)\times\mathbb R;\mathbb C)`$ to $`C(\mathbb R;\mathbb C)`$; Tonelli makes
$`\varphi_0\mapsto P^L_t(\varphi_0,A)`$ Borel. The identification with Part I's kernel is the displayed identity of laws.
*Step 1 (lift).* For bounded Borel $`\mathfrak h`$, with $`P^L_t\mathfrak h(\varphi_0):=\mathbb E_{\mathbb P}\,\mathfrak h(\Psi(\varphi_0,\cdot)(t))`$, Fubini on $`\bar\Omega`$ and
$`\mu_L=\varsigma_L\,\mathfrak g_L`$ give $`\int P^L_t\mathfrak h\,\mathrm d\mu_L=\mathbb E_{\bar{\mathbb P}}[\varsigma_L(\Phi)\mathfrak h(\psi(t))]`$ (with the everywhere defined
$`\psi=\Psi(\Phi,\omega)`$ of the setting). In particular $`\mu_LP^L_t`$ is a probability measure with $`\mu_LP^L_t(C_{{\rm per},L})=1`$
($`\mathfrak g_L(C_{{\rm per},L})=1`$ and $`\psi(t)\in C_{{\rm per},L}`$ for $`\varphi_0\in C_{{\rm per},L}`$). *Step 2 (reduction).* By PF Lemma 12.1 it
suffices that $`\mu_LP^L_t`$ and $`\mu_L`$ have the same coefficient-vector law on $`\mathbb C^{\mathbb Z_L}`$, and by PF SF8 (with bounded
Lipschitz tests) that for every finite $`J\subset\mathbb Z_L`$ and bounded Lipschitz $`f:\mathbb C^J\to\mathbb R`$, with
$`\widehat g_J:=(\widehat g(n))_{n\in J}`$,
```math
\mathbb E_{\bar{\mathbb P}}\big[\varsigma_L(\Phi)f(\widehat{\psi(t)}_J)\big]=\mathbb E_{\bar{\mathbb P}}\big[\varsigma_L(\Phi)f(\widehat\Phi_J)\big]\ \Big(=\int f(\widehat{\varphi_0}_J)\,\mu_L(\mathrm d\varphi_0)\Big). \tag{9.1}
```
*Step 3 (Galerkin identity).* For dyadic $`N`$ with $`J\subseteq\mathcal I_N`$, Corollary S8.7 with $`\upsilon(a):=f((a_n)_{n\in J})`$
(note $`\widehat{\psi_N(t)}(n)=a_n(t)`$ and $`\widehat\Phi(n)=a_{0,n}`$ for $`n\in\mathcal I_N`$; the $`a`$, $`\psi_N`$ of the setting are those of
Corollary S8.7) gives
```math
\mathbb E_{\bar{\mathbb P}}\big[\varsigma_N(\Phi)f(\widehat{\psi_N(t)}_J)\big]=\mathbb E_{\bar{\mathbb P}}\big[\varsigma_N(\Phi)f(\widehat\Phi_J)\big]. \tag{9.2}
```
*Step 4 (limit).* $`\big|\mathbb E[\varsigma_Nf(\widehat{\psi_N(t)}_J)]-\mathbb E[\varsigma_Lf(\widehat{\psi(t)}_J)]\big|\le\|f\|_\infty\mathbb E_{\mathfrak g_L}|\varsigma_N-\varsigma_L|+\mathsf Z_L^{-1}\mathbb E|f(\widehat{\psi_N(t)}_J)-f(\widehat{\psi(t)}_J)|`$.
The first term tends to $`0`$ by PF Lemma 7.3(b) (Lean `truncGibbs_tendsto_gibbs`), the second by Proposition
S9.5 and SF-G. Likewise $`|\mathbb E[\varsigma_Nf(\widehat\Phi_J)]-\mathbb E[\varsigma_Lf(\widehat\Phi_J)]|\le\|f\|_\infty\mathbb E|\varsigma_N-\varsigma_L|\to0`$. Letting
$`N\to\infty`$ in (9.2) gives (9.1). $`\square`$

**Corollary S9.6 (the form used by the paper).** Assume [R1]–[R5]. Let $`\Phi:\Omega\to C(\mathbb R;\mathbb C)`$ be
$`\mathcal F`$-measurable, independent of $`\mathcal G`$, with law $`\mu_L`$, and let $`\psi(t):=\Psi(\Phi(\cdot),\cdot)(t)`$, which is defined for
every $`\omega`$ by the extension convention of [R5] (and equals $`\Psi_L(\Phi,z_L)(t)`$ wherever $`\Phi\in C_{{\rm per},L}`$, i.e. almost
surely). Then $`\mathrm{Law}_{\mathbb P}\psi(t)=\mu_L`$ for every $`t\ge0`$.

*Proof.* $`\psi(t)`$ is $`\mathcal F`$-measurable (composition of $`\omega\mapsto(\Phi(\omega),\omega)`$ with the
$`\mathcal B(C(\mathbb R;\mathbb C))\otimes\mathcal G`$-measurable map $`\Psi`$ and evaluation at time $`t`$). SF-F with
$`\Upsilon(\varphi_0,\omega):=\mathbf 1_A(\Psi(\varphi_0,\omega)(t))`$ gives
$`\mathbb P(\psi(t)\in A)=\int P^L_t(\varphi_0,A)\,\mu_L(\mathrm d\varphi_0)=\mu_L(A)`$ by Theorem S9. (This is also Part I Proposition
S6.3(c) combined with Theorem S9.) $`\square`$

This is exactly what tex L981 and L1072–1073 assert, and it is the one-time input to L747, which additionally uses
the stationarity of path windows (Remark 9.8; Part I Proposition S6.4). In the synchronous coupling (L1067–1073) the
pair $`(\Phi_K,\Phi_L)`$ is independent of the common noise, so each of $`\Phi_K,\Phi_L`$ is independent of $`\mathcal G`$, and
Corollary S9.6 applies to each volume separately (with the solution map of that volume); nothing is claimed about the
joint law of $`(\psi_K(t),\psi_L(t))`$ beyond its marginals (Part I Proposition S6.6).

> **Remark 9.7 (uniform convergence of $`\Pi_Nz_L`$; not needed).** One may also ask for convergence of the
> projected linear objects on compact windows. Theorem S9 needs only the $`L^{2p}(\bar\Omega\times[0,T]\times\mathbb T_L)`$
> convergence of Lemma S9.1(c). If a consumer needs $`\sup_{[0,T]\times\mathbb R}|\Pi_Nz_L-z_L|\to0`$ a.s., it follows
> from PF interface I7 (random-block lemma) applied to the dyadic blocks of $`z_L`$ on $`[0,T]\times[-\pi L,\pi L]`$: the
> fixed-point tails (iii) hold as in PF Lemma 7.2 by Lemma S8.4(c) (block variances at most
> $`(2\pi L)^{-1}\sum_{n\text{ in the block}}\lambda_n^{-1}`$), and the pathwise moduli (ii) hold with $`\theta_0=\frac14`$, exponent $`4`$ and
> $`C_{L,T}\sup_nH_n/(1+|n|)`$, $`H_n`$ the $`\frac14`$-Hölder constant of $`\beta_n`$ on $`[0,T]`$, which is a.s. finite by the
> Kolmogorov estimate of Lemma 2.8, `InfiniteVolume.kolmogorov_continuity_estimate` (eighth moments of $`H_n`$ bounded uniformly in $`n`$) and Borel–Cantelli
> over $`n`$. This is routine and not written out.

> **Remark 9.8 (scope).** Theorem S9 is a statement about one-time marginals. The space-time stationarity of
> path windows used at L747 (in the proof of Corollary 3.6) needs, in addition, the restart
> identity, the independence of the future noise from the past, and spatial translation equivariance (Part I §6,
> Proposition S6.4; its proof does not use the Markov property). No uniqueness
> of the invariant measure, no time reversal and no strong Markov property is claimed or used.

---

# Appendices

## A. Constants and their dependence (Part I)

| Constant | Defined in | Depends on |
|---|---|---|
| Riemann-sum constants $`M^{-1}+\pi`$, $`M^{-1}+4`$ | Lemma S3.2 | $`M`$ only through $`M^{-1}`$; bounded for $`M\ge1`$ |
| $`A_M=16\max(1,M^{-1})`$ | Theorem S3.6 | $`M`$; equals $`16`$ for $`M\ge1`$ |
| $`6`$ | Lemma S3.3 | universal |
| $`C_0\le150`$ | Lemma S3.4 | universal |
| $`\varkappa_p\le2^p`$; the factors $`2^{-p}`$, $`2^{p+1}`$ | Lemma S4.1(e) | $`p`$ |
| $`\varrho_*=\varrho+1`$, $`\tau_0(\varrho,\varrho_z)`$ | Proposition S4.3 | $`p`$, $`\varrho`$, $`\varrho_z`$ |
| $`\varrho_*`$, $`\Lambda`$ | Theorem S4.5(b), Lemma S4.6 | $`p`$, the data bounds, $`T`$ (not $`M`$) |
| $`\alpha_p=2/(p-1)`$, $`d_{\alpha_p}`$, $`B_{1,p}`$, $`C_p`$ | Lemma S5.1, Proposition S5.2 | $`p`$ only |
| $`C_{0,p}=C_p+1`$ | Corollary S5.3 | $`p`$ only |
| $`2`$ (in front of the source term) | Lemma S6.7 | universal (the paper's $`C`$ at L1100–1106) |
| $`4`$, $`(C_p+1)(1+4eC_0\sqrt\lambda)`$ | Corollary S6.5(b) | $`p`$ (via $`C_p`$); uniform in $`M\ge1`$ |
| bounds for $`\Xi`$ and its derivatives (a); $`C_T`$ in (d) | Lemma S6.8 | (a): $`K,L,T`$; (d): $`T`$ only, uniform in $`K\ge L\ge10`$ |

The estimates the paper asserts uniformly in the volume are uniform here: the linear bounds (S-Z) for $`M\ge1`$ (paper:
$`M\ge10`$), the pointwise bound (S-P) for all $`M\gt 0`$, the coupling inequality (S-C) with a universal constant. The solution
theory of §4 has no volume dependence at all; the kernels $`P^M_t`$ and the law $`\mathfrak z_M`$ are fixed-volume objects and
enter the uniform estimates only through Corollary S6.5.

## B. Remarks on the argument and on the paper

1. **Replaced proof steps (Deviation 20).** For two chains of steps in the paper's proofs, Part I supplies the
   conclusions their consumers use, by different proofs, and not the intermediate statements.
   (a) **Lemma 3.2 (`measure:lem-pointwise`) at $`\beta=0`$ is Corollary S5.3** (through Lemmas S2.4, S2.5, S4.1(e), S5.1
   and Proposition S5.2). Replaced: the classical inequality (eq-pointwise-p2) for $`\chi_L`$ (L560–571), the
   maximum-principle step (L572–576) and [MW20a, Thm 4.2]. Unchanged: the conclusion (eq-pointwise) of L541–543 at
   $`\beta=0`$, with $`C`$ depending only on $`p`$ and uniform in $`L\ge10`$ and in the datum (L545); hence its use in the unit-box
   tail of Corollary 3.6 (L751) and everything downstream. Not supplied: the case $`0\lt \beta\lt \frac1{p+1}`$ of Lemma 3.2,
   which is used only in the proofs of Proposition 3.1 and Lemma 3.3 (L600–603); the formalization does not need it
   (Deviation 14).
   (b) **The Duhamel bound at L1103–1106 is Lemma S6.7** (with $`C=2`$; through Lemma S2.7 and Lemma S4.1(c), (d)).
   Replaced: the classical identity (eq-Wasser-6) and the differential inequality (eq-Wasser-7) (L1089–1102) in the
   proof of Lemma 3.14, and the monotonicity of gradients of convex functions used there (now Lemma S4.1(d)). The
   positivity of the heat kernel used at L1103 is Lemma S2.4(b); Lemma 3.12 (`measure:lem-heat-CE`) is still used
   as in the paper. Unchanged: the weighted $`\mathcal C\mathcal E^{2\theta}`$ bound of L1107–1114 (the
   paper's proof from the Duhamel bound and Lemma 3.12), which is all that the following steps (eq-Wasser-8)
   (L1115–1122) and the rest of the proof of Lemma 3.14 use.
   *Why.* The classical forms need $`C^{1,2}`$ regularity of the remainders, i.e. interior Schauder theory (item 4), which
   this note avoids by mollifying in $`x`$ only. No lemma, proposition or corollary of the paper changes its statement;
   only intermediate proof steps are replaced.
2. **The notion of solution.** The paper never says what "the solution of (eq-psiL)" is. Here it is
   $`\psi=\Psi_M(\Phi,z_M)`$: $`\psi-z_M`$ is the unique bounded uniformly continuous mild solution of the remainder equation
   (Theorem S4.5), and $`\psi`$ satisfies the distributional equation almost surely (Lemma S6.2(e)). Uniqueness is claimed
   in this mild class only; uniqueness among all distributional solutions is neither claimed nor needed. The law of
   $`\psi`$ is $`(\Psi_M)_*(\mathrm{Law}(\Phi)\otimes\mathfrak z_M)`$ (Proposition S6.3(d)), so every probabilistic statement about "the
   solution" is independent of the realization (Corollary S6.5(c)); this is what lets Corollary 3.6, stated for one
   solution, be applied to the marginals of the synchronous coupling (L1149, L1054–1059).
3. **No Itô calculus is needed** (L605, L1164, L1172–1178). All stochastic integrals have deterministic integrands
   (Wiener integrals of an isonormal pair). The paper's "Itô isometry for the Fourier modes" is replaced by the Wiener
   isometry plus Parseval for the periodized kernel (Lemma S3.2), with the same bounds, valid for all times and
   uniformly in $`M\ge1`$. The Fourier modes are OU processes defined by integration by parts against continuous Brownian
   paths (Proposition S3.9); their stationary variance $`2/\langle n\rangle^2`$ matches $`\mathfrak g_M`$ (a consistency check of
   the normalizations $`\mathbb E|g_n|^2=2`$ and $`\sqrt2\zeta`$).
4. **Classical identities without stated regularity** (L561–565, L1092–1100). The computations of
   $`(\partial_t-\Delta)|\varphi_L|^2`$ and $`(\partial_t+2-\Delta)|\varrho_{K,L}|^2`$ presuppose $`C^{1,2}`$ regularity. It holds for
   $`t\gt 0`$ by interior parabolic Schauder estimates (the forcing is locally Hölder), which the paper does not mention. The
   write-up avoids Schauder theory: it mollifies in $`x`$ only, which commutes with the semigroup, and proves exactly the
   integrated statements the proofs consume — the Duhamel inequality of L1103–1106 (Lemma S6.7, with $`C=2`$) and the
   interior bound of L572–576 (Proposition S5.2). This is Deviation 20 (item 1).
5. **[MW20a, Thm 4.2] is replaced** (L572–576; item 1(a)) by an explicit barrier (Lemma S5.1), for $`\beta=0`$ and every real $`p\gt 1`$, with
   a constant depending only on $`p`$, uniformly in the datum and the volume. The case $`\beta\gt 0`$ is not
   addressed: with the discontinuous coefficient the uniform mollification error fails (Remark after Corollary S5.3);
   the formalization does not need it (Deviation 14).
6. **Space-time stationarity (L747)** is correct as stated for forward time shifts and all spatial shifts, given
   invariance, but its proof needs more than "invariance of $`\mu_L`$ and of the noise": (i) the restart identity of the
   linear object, $`z(s+\cdot)-S(\cdot)z(s)=z[\theta_sW]`$, which rests on a Fubini lemma for Wiener integrals (Lemmas S1.5,
   S3.7(c)); (ii) independence of past and future noise windows; (iii) the translation invariance of $`\mu_M`$
   (`map_translate_gibbs`) and of the Gaussian law $`\mathfrak z_M`$; (iv) Theorem S9. With the restart identity, one-time
   invariance suffices: no finite-dimensional chains are needed (Proposition S6.4). The window $`[0,\frac12]`$ of
   $`[0,T]`$ is covered by the forward shift (Corollary S6.5(a)).
7. **The coupled noises** (L1067–1071, L1084–1088, L1150–1161). With $`\zeta_M(h)=\zeta(h\mathbf 1_{[-\pi M,\pi M)})`$ "the periodic
   noise agreeing with $`\zeta`$ on the cylinder" is exact and unique (Lemma S1.7(b), (c)). (eq-Wasser-5) is the formal
   whole-line version; it must not be read as independent noises outside $`[-\pi L,\pi L]`$, and the kernel form of
   L1156–1161 (Proposition S6.6(c)) is the one to which the isometry applies, as the paper does.
8. **Interior derivatives of $`Z`$** (L1167–1171). "These derivatives exist" needs a bridge: the continuous version of $`Z`$
   is $`C^1`$ with continuous mixed derivative on the interior rectangle, and its derivatives are the Wiener integrals of
   the differentiated kernels (Lemma S6.8(a)–(c), via Lemma S3.10); and these kernels satisfy
   $`\|\partial_t^a\partial_x^b\kappa\|_H^2\le C_T(1+L)e^{-L^2/C_T}`$ uniformly in $`K\ge L\ge10`$ (Lemma S6.8(d)), the uniformity in $`K`$ that the
   one line at L1162–1166 leaves implicit. An alternative that avoids derivatives and the Sobolev
   step: on the interior rectangle $`\mathbb E|Z|^2\le\varepsilon_L^2:=C(1+L)^Ce^{-cL^2}`$ and
   $`\mathbb E|Z(t,x)-Z(s,y)|^2\le\min\{4\varepsilon_L^2,64(|t-s|^{1/2}+|x-y|)\}`$; running a variant of the chaining of Lemma S3.4 in which
   the increment bound is truncated at $`4\varepsilon_L^2`$, over the $`O(L)`$ unit boxes gives $`\mathbb E\sup|Z|\le C(1+L)^{C}\varepsilon_L\log(2+\varepsilon_L^{-1})^{3/2}`$, still $`\le Ce^{-cL^2}`$. This is a
   possible simplification for Lean; it does not change any statement.
9. **Monotonicity without convexity** (item 1(b)). L1095–1102 uses monotonicity of gradients of convex
   functions. Lemma S4.1(d) proves the needed inequality directly:
   $`\mathrm{Re}((F(a)-F(b))\overline{(a-b)})\ge(|a|^p-|b|^p)(|a|-|b|)\ge0`$. Likewise $`|F(a)-F(b)|\le(|a|+|b|)^p`$ is the only growth
   bound in (eq-Wasser-7).
10. **Range of $`p`$ and regularity of $`F`$.** Everything in Part I holds for all real $`p\gt 1`$ and uses only that $`F`$ is $`C^1`$
   with $`\|DF(z)\|\le p|z|^{p-1}`$ (local Lipschitz bound), $`|F(z)|=|z|^p`$, monotonicity and the dissipativity inequality.
   No second derivative of $`F`$ or of the potential is used.
11. **Uniformity in the volume.** The uniform estimates hold for $`M\ge1`$ (linear object), for all $`M\gt 0`$ (barrier,
    coupling inequality); fixed-volume constants never enter them (§A).
12. **Coupling measures on which space.** Part I takes $`\gamma`$ on $`C(\mathbb R;\mathbb C)^2`$ (the carrier of `InfiniteVolume.gibbs`). The
    paper's $`\Gamma(\mu_K,\mu_L)`$ and $`\mathcal W`$ live on $`\mathcal C\mathcal E^\theta(\mathbb R)^2`$ (L1036–1039). The transfer (bounded
    continuous functions lie in $`\mathcal C\mathcal E^\theta`$; Borel structures are compatible on the periodic functions) belongs
    to the formal proofs of Lemma 3.14 and Proposition 3.11 (Deviations 3 and 18), not to Part I.
13. **Choices.**
    (i) Hamiltonian refresh versus backward Kolmogorov equation for finite-dimensional invariance: a Part II matter
    (§II.B, item 1); Part I's interface to Part II ([R1]–[R5], §D) is the same for both.
    (ii) Full Corollary 3.6 versus its fixed-window consequence: Part I supplies full space-time stationarity
    (Proposition S6.4) and the unit-window tail (Corollary S6.5(b)), so the full corollary costs only the paper's
    covering argument and Lemma 2.7 (`prelim:lem-maximum-tail`); the proof of Lemma 3.14 needs only fixed windows.
    The formalization proves the full corollary (`InfiniteVolume.Stochastic.cor_Ltx_bound_of_invariant`).
    (iii) The carrier for the remainder is $`X=BUC(\mathbb R;\mathbb C)`$. It handles the non-periodic difference $`r`$
    of Lemma S6.7 and the periodic remainders uniformly; every field in Part I is periodic or a difference of two periodic
    fields, so uniform continuity costs nothing, while plain bounded continuous functions would break the strong
    continuity of the semigroup on which §2 and §4 rest (§C.1).
14. **Measurability of the continuous version.** The linear object is a fixed Borel function of countably many Wiener
    integrals (Definition S3.5). This makes its law independent of the isonormal pair (Theorem S3.6(c)) and makes the
    restart identity a statement about two continuous fields that agree on a countable dense set; any other construction
    would need an indistinguishability argument.
15. **The paper's chaining sketch** (L614–618, L1183) is correct; Lemma S3.4 writes it out with parabolic grids (temporal
    mesh $`4^{-m}`$, spatial mesh $`2^{-m}`$), a moment-based Gaussian maximal inequality, and the extension step. The paper's
    "Gaussian maximum estimate" at L1183 (expected maximum $`C\sigma\sqrt{\log N}`$) is Lemma S3.3 with $`q=1`$.

## C. Formalization notes

### C.1 Carriers

- Noise: an isonormal process $`\mathbf W`$ on $`H\oplus H`$ with $`H`$ = `Lp ℝ 2 (volume.restrict (Set.Ioi 0 ×ˢ Set.univ))` on
  `ℝ × ℝ`; $`W_j:=\mathbf W\circ\iota_j`$; the complex noise is a definition. Kernels $`k^M_{t,x}`$ enter $`H`$ through
  `MemLp.toLp`. Window $`\sigma`$-algebras include the null sets.
- State space: $`C_{{\rm per},M}`$ as a closed subset of `C(ℝ, ℂ)` (the carrier of `gibbs p M`). The remainder space
  $`X`$: the closed subspace of uniformly continuous elements of `ℝ →ᵇ ℂ` (complete). Plain `ℝ →ᵇ ℂ` is not an
  alternative: $`S_b(t)`$ is not strongly continuous on bounded continuous functions, so the joint continuity of Lemma
  S2.3(a), the Duhamel operator of Lemma S2.4(a), (d), (e) and the Picard scheme of Proposition S4.3 would all fail.
- Paths: $`\mathcal Z_M,\mathcal P_M`$ as closed subsets of `C(ℝ × ℝ, ℂ)` with the clamping convention $`\psi(t,x):=\psi(\max(t,0),x)`$,
  which avoids subtypes of the time domain; laws are `Measure`s on these; $`P^M_t`$ is a `ProbabilityTheory.Kernel`
  on `C(ℝ, ℂ)`.
- Fourier indices: $`k\in\mathbb Z`$ with $`n=k/M`$, as in `InfiniteVolume/Periodic/`.

### C.2 Interfaces

| Interface | Results | Statement shape |
|---|---|---|
| I-N noise | S1.1–S1.7 | `IsIsonormalPair P W`; window σ-algebras; `θ s`; independence; Wiener–Fubini; `ζ_M` and agreement |
| I-K heat semigroup | S2.1–S2.4, S2.8 | kernel identities; `S b t` on $`X`$; Duhamel operator `D b` on `C([0,T], X)` |
| I-KD regularization | S2.5–S2.7 | classical regularity for smooth-in-$`x`$ data; weak maximum principle; Kato–Duhamel |
| I-Z linear object | S3.1–S3.10 | `linearObject M W' : Ω → 𝒵_M` measurable; `law = 𝔷_M`; bounds uniform in `1 ≤ M`; restart; OU modes; differentiable versions |
| I-D deterministic | S4.1–S4.7 | `Ψ M : C_per M × 𝒵_M → 𝒫_M` continuous; mild equation; cocycle; equivariance; stability |
| I-B barrier | S5.1–S5.3 | `∀ φ z, sup ≤ C_p * (1 + sup)` |
| I-M Markov | S6.2–S6.3 | `sheKernel p M t` ($`P^M_t`$); conditional Markov identity; Chapman–Kolmogorov; Feller; (e) identification with the kernel of Theorem S9 |
| I-St stationarity | S6.4–S6.5 | hypothesis `∀ t, (sheKernel p M t).Invariant (gibbs p M)` (Theorem S9; `Kernel.Invariant κ μ` is `μ.bind κ = μ`) ⇒ shift-invariance of `Law ψ` |
| I-C coupling | S6.6–S6.8 | marginals; kernel formula for `Z`; pathwise Duhamel inequality; interior derivatives |

### C.3 Code adapted from RegularityStructures

Parts of the Lean proof of §§1 and 6 (isonormal processes, Gaussian families, the white noise, noise windows and their
independence, the conditional Markov property from a restart map, the Markov kernel of the solution map) and a
Gronwall lemma used in §4 adapt code from RegularityStructures (Scott Armstrong, Apache License 2.0); see
[`THIRD_PARTY/RegularityStructures/`](../../THIRD_PARTY/RegularityStructures/). The two-parameter chaining of
Lemma S3.4 replaces a Kolmogorov–Chentsov theorem.

### C.4 Lean declarations

Names are in the namespace `InfiniteVolume.Stochastic` unless they start with `InfiniteVolume.`; files are in
[`InfiniteVolume/Stochastic/`](../../InfiniteVolume/Stochastic/) unless stated.

| Result | Lean declarations | File |
|---|---|---|
| Def. S1.1, S1.3, S1.6, Lemmas S1.2, S1.4, S1.7 | `IsIsonormalPair`, `cnoise`, `perNoise`, `windowSigma`, `shiftNoise`, `IsIsonormalPair.indep_windowSigma`, `IsIsonormalPair.isIsonormalPair_shiftNoise` | `Noise.lean`, `NoiseWindow.lean` |
| Lemma S1.5 | `IsIsonormalPair.wienerFubini` | `WienerFubini.lean` |
| Lemmas S2.1, S2.2 | `gaussKer`, `perHeat`, `perHeat_spec`, `perHeat_fourier`, `perHeat_mass_chapman` | `HeatKernel.lean` |
| Lemmas S2.3, S2.4 | `heatSG`, `duhamelD` | `HeatSemigroup.lean`, `Duhamel.lean` |
| Lemmas S2.5–S2.7 | `classical_regularity`, `weak_maximum_principle`, `kato_duhamel` | `ClassicalRegularity.lean`, `MaxPrinciple.lean`, `KatoDuhamel.lean` |
| Lemma S2.8 | `kernel_identity` | `WeakFormulation.lean` (formalized; not used by the main results) |
| Def. S3.1, Lemma S3.2 | `heatKerM`, `integral_heatKerM_sq_le`, `integral_heatKerM_sub_sq_le` | `KernelBounds.lean` |
| Lemmas S3.3, S3.4 | `gaussian_chaining` | `Chaining.lean` |
| Def. S3.5, Thm. S3.6 | `linearObject`, `linLaw`, `IsIsonormalPair.linearObject_moments`, `IsIsonormalPair.linearObject_box` | `LinearObject.lean` |
| Lemma S3.7 | `IsIsonormalPair.zRestart_linearObject` | `LinearRestart.lean` |
| Lemma S3.8 | `IsIsonormalPair.linearObject_weak` | `WeakFormulation.lean` (formalized; not used by the main results) |
| Prop. S3.9 | `brownMode`, `ouMode`, `IsIsonormalPair.coeff_linearObject` | `OUModes.lean` |
| Lemma S3.10 | `IsIsonormalPair.exists_differentiable_version` | `DifferentiableVersion.lean` |
| Lemma S4.1 | `nlsNonlin_monotone`, `nlsNonlin_dissipative` | `Nonlinearity.lean` |
| Def. S4.2, Prop. S4.3, Lemma S4.4, Thm. S4.5 | `existsUnique_isRemSol`, `shePsi`, `shePsi_restart` | `RandomPDE.lean` |
| Lemma S4.7 | `weak_formulation` | `WeakFormulation.lean` (formalized; not used by the main results) |
| Lemma S5.1, Prop. S5.2, Cor. S5.3 | `local_barrier`, `remainder_interior_bound`, `shePsi_interior_bound` | `MaxPrinciple.lean`, `Barrier.lean` |
| Def. S6.1, Lemma S6.2 | `sheSol`, `IsIsonormalPair.sheSol_restart` | `SolutionMap.lean` |
| Prop. S6.3 | `sheKernel`, `IsIsonormalPair.condExp_sheSol`, `sheKernel_add`; `InfiniteVolume.conditional_markov_from_restart` | `Markov.lean`; `Probability/ConditionalMarkov.lean` |
| Prop. S6.4, Cor. S6.5 | `map_stShift_shePathLaw`, `shePathLaw_unit_box_tail`, `cor_Ltx_bound_of_invariant` | `Stationarity.lean` |
| Prop. S6.6, Lemma S6.7 | `isCoupling_sync_of_invariant`, `sync_duhamel_ineq` | `SyncCoupling.lean` |
| Lemma S6.8 | `interior_noise_decay` | `InteriorNoise.lean` |
| Lemma S7.1 | `gronwall_piecewise` | `Langevin/Brownian.lean` |
| Lemmas S7.2, S7.3, Prop. S7.4, Lemma S7.5 | `gibbsLawU`, `refreshKernel_invariant`, `refreshRem_le` | `Langevin/Hamiltonian.lean` |
| Lemma S7.6 | `continuous_langevinSol` | `Langevin/PathwiseEquation.lean` |
| Lemma S7.7, Prop. S7.8, Thm. S7.9 | `refreshChain_law`, `refreshChain_l1_error`, `langevin_gibbs_invariant` | `Langevin/RefreshChain.lean` |
| Lemmas S8.1–S8.3 | `isLangevinPotential_galPotE`, `map_galGibbs_galEquiv` | `Galerkin/GalerkinPotential.lean` |
| Lemma S8.4, Thm. S8.6, Cor. S8.7 | `IsIsonormalPair.isStdBrownian_galBrown`, `galLan_invariant`, `galerkin_weighted_identity` | `Galerkin/GalerkinEquation.lean` |
| Lemma S9.1 | `linPart`, `map_linPart`, `lintegral_proj_sub_linPart_le` | `Galerkin/LinearLaw.lean` |
| Lemmas S9.2–S9.4, Prop. S9.5 | `duhamelPart_tail_le`, `galLanSol_coeff_sub_le`, `nonlin_highMode_le`, `tendstoInMeasure_galSlice_coeff` | `Galerkin/GalerkinLimit.lean` |
| Thm. S9, Cor. S9.6 | `gibbs_invariant_she`, `IsIsonormalPair.map_timeSlice_sheSol_gibbs` | `Galerkin/Invariance.lean` |

### C.5 Formalization gaps glossed over in the text (all easy)

- **Lemma S6.2(b).** The factorization through the restriction uses the continuous map
  $`\iota_s:y\mapsto y(\cdot\wedge s,\cdot)`$ from periodic fields on $`[0,s]\times\mathbb R`$ to periodic fields on $`[0,\infty)\times\mathbb R`$,
  together with causality (Theorem S4.5(c)); it is written out in the proof.
- **Lemma S2.5.** The change of variables over the triangle $`\{r,s\ge0,\ r+s\le t\}`$ is a Fubini statement for $`X`$-valued
  integrals. In Lean take Bochner (or interval) integrals, not Riemann integrals, and reduce to scalar Fubini through
  the point evaluations $`f\mapsto f(x)`$, which are continuous linear functionals on $`X`$ and separate points.
- **Definition S1.6.** $`\mathsf H^M`$ as "measurable, $`2\pi M`$-periodic in $`y`$, square-integrable over a period" is awkward as an
  `Lp` space. Define instead $`\mathsf H^M:=L^2((0,\infty)\times[-\pi M,\pi M))`$, with $`J_M`$ the extension by $`0`$ and $`P_M`$ the
  periodization; periodic integrands are restricted to the fundamental domain before applying $`\zeta_M`$. Lemma S1.7(b),
  (c) carry over verbatim.
- **Proposition S6.3(b) with `InfiniteVolume.conditional_markov_from_restart`.** This statement takes a restart map
  $`\mathsf R_{s,t}:E\times\Omega\to E`$ on the whole state space $`E=C(\mathbb R;\mathbb C)`$, measurable for $`\mathcal B(E)\otimes\mathcal G_{(s,\infty)}`$, with the law
  hypothesis for every $`x\in E`$. Use $`\mathsf R_{s,t}(x,\omega):=\Psi_M(x,z_M[\theta_sW](\omega))(t)`$ for $`x\in C_{{\rm per},M}`$ and $`\mathsf R_{s,t}(x,\omega):=x`$
  otherwise ($`C_{{\rm per},M}`$ is closed, so $`\mathsf R_{s,t}`$ is measurable); this matches the $`\delta_\varphi`$ convention of $`P^M_t`$.

## D. Interface with Part II

### D.1 Required from Part II

Only **Theorem S9**, in the following form: for every $`M\gt 0`$ (the paper needs every dyadic $`M\ge10`$) and every $`t\ge0`$,
```math
\mu_MP^M_t=\mu_M,
```
with $`P^M_t`$ the kernel of Proposition S6.3, i.e. built from the solution map $`\Psi_M`$ of Theorem S4.5(f) and the law
$`\mathfrak z_M`$ of Theorem S3.6. Theorem S9 is stated for this kernel (Proposition S6.3(e)). Equivalently: if $`\Phi\sim\mu_M`$ is
independent of $`W`$, then $`\mathrm{Law}(\Psi_M(\Phi,z_M[W])(t))=\mu_M`$ (Corollary S9.6). Consumers in Part I: Proposition S6.4,
Corollary S6.5(a), Proposition S6.6(a). No other result of Part II is used.

### D.2 Provided to Part II

The single interface table is §II.D: Part II consumes exactly [R1]–[R5], supplied by Definitions S1.1, S1.3 ([R1]),
Proposition S3.9(a) ([R2]), Theorem S3.6(a), (c) and Proposition S3.9(b) ([R3]), Lemma S2.3(a), (b) with $`b=1`$ ([R4]), and
Theorem S4.5(f) with Lemma S6.2(a), (e) ([R5]). It does not use continuous dependence on $`(\varphi,z)`$, Lemma S4.6, the
barrier (§5), the Markov property or Proposition S6.3(a)–(d), restart, stationarity, the coupling, or the supremum
bounds of $`z_M`$. Lemma S3.4 (general Gaussian fields) and Lemma S4.6 (additive perturbations) are available as optional
tools; §§7–9 do not use them.

---

## II.A Constants and their dependence (Part II)

| Constant | Where | Depends only on |
|---|---|---|
| $`c_v,\ m_*=\frac{m(m+1)}2,\ C_1`$ | Lemma S7.5 | $`A,m,C_U`$ |
| $`\mathsf Z_U`$, $`\mathfrak m_k`$, $`\mathfrak n_k`$, $`m^\gamma_k`$ | Lemma S7.2, SF-D | $`k,d,c_U,C_U`$ and $`\mathsf Z_U`$; $`\mathsf Z_U\ge\int e^{-A(1+\lvert q\rvert)^{m+1}}\mathrm dq`$ bounds $`\mathsf Z_U^{-1}`$ by $`(d,A,m)`$ |
| $`c_{\rm int}(k),\ c_{\rm mom}(k),\ C_8`$ | Prop. S7.8 | $`d,A,m,c_U,C_U,K_U,T,k`$ |
| $`\alpha_N=(d_N/2\pi L)^{1/2}`$, $`A_N`$; $`m=p`$, $`c_U=\frac12`$, $`C_U=0`$, $`K_U=0`$, $`d=2d_N\le4NL+2`$ | Lemma S8.2 | $`p,L,N`$ |
| $`c^\gamma_N`$, $`\mathsf Z_N`$, $`\mathsf Z_{U_N}`$ | Lemma S8.3 | $`p,L,N`$ |
| $`C_p'=2^pc^{\rm G}_{2p}`$ | Lemma S9.1 | $`p`$ |
| $`\delta_N`$, $`\sigma_N`$ | §II.0 | $`L,N`$ ($`\to0`$ as $`N\to\infty`$ at fixed $`L`$) |
| $`C_{p,L}`$, $`c_p`$ | Lemma S9.4 | $`p,L`$ |
| $`\lVert\psi\rVert_T=\sup_{t\le T}\lVert\psi(t)\rVert_\infty`$ | §9 | random, finite on $`\Omega\times C_{{\rm per},L}`$ |

Theorems S7.9, S8.6, S9 and Corollaries S8.7, S9.6 contain no constants. All constants are fixed-volume
constants; nothing in Part II is claimed uniformly in $`L`$, and none of these constants enters the estimates
that the paper asserts uniformly in $`K,L\ge10`$ (they enter only through the qualitative statement
$`\mu_LP^L_t=\mu_L`$). $`\mathsf Z_L^{-1}`$ enters only Step 4 of Theorem S9. Order of limits, as required: $`h\to0`$ at
fixed $`N,L`$ (inside Theorem S7.9 applied to $`U_N`$), then $`N\to\infty`$ along dyadic $`N`$ at fixed $`L`$ (Theorem S9);
no estimate of the refresh scheme uniform in $`N`$ is used.

---

## II.B Remarks on Part II

1. **Hamiltonian refresh versus backward Kolmogorov equation.** §7 uses the refresh route. It is simpler than one
   might expect: the Galerkin potential is convex (Lemma S8.2(d)), so the drift is monotone and the chain-to-SDE
   convergence (Proposition S7.8) is a global pathwise Gronwall estimate with no localization, no stopping times and
   no non-explosion argument; all moments come from the exact stationarity of the chain (Lemma S7.7(b)). The only
   $`C^2`$ input is $`U_N\in C^2`$ (for Liouville), which holds for all $`p\gt 1`$ because $`V_p`$ is $`C^2`$; the expansion (Lemma S7.5) uses only the local Lipschitz
   bound of $`\nabla U_N`$. *What the alternative would need:* regularity of $`u(t,x)=\mathbb Ef(\mathrm{Lan}_N(x,\sqrt2B)(t))`$ to
   second order in $`x`$ (second derivatives of the flow in the initial datum, i.e. $`D^3U_N`$, which does not exist
   for $`1\lt p\le2`$, so an extra regularization of $`F`$ and limit), an Itô-free derivation of
   $`\partial_tu=\Delta u-\nabla U_N\cdot\nabla u`$, growth bounds for $`u`$ and its derivatives, the integration by parts
   $`\int(\Delta u-\nabla U_N\cdot\nabla u)e^{-U_N}=0`$ with tail control (a Gaussian integration by parts covers only the
   Gaussian part), and the passage from $`\frac{\mathrm d}{\mathrm dt}\int u(t)\,\mathrm d\nu_N=0`$ to invariance. Substantially more
   infrastructure.
2. **Comparison in $`L^2`$ in §9.** An alternative is to compare Galerkin and continuum solutions in
   $`C(\mathbb T_L)`$ via heat smoothing ($`\|S(r)\Pi_N\|_{C\to C}\lesssim_L1+r^{-1/4}`$) and uniform convergence of the
   projected linear objects on compact windows. Part II instead compares Fourier coefficients through the
   $`L^2`$ identity of Lemma S9.3, in which the monotone part of the nonlinearity is dropped; the error is a
   functional of the fixed continuum solution only, and is controlled by Gaussian $`L^{2p}`$ bounds of the high
   modes of the linear part (Lemma S9.1(c), which rests on the identity $`\mathrm{Law}(S(t)\Phi+z_L(t))=\mathfrak g_L`$)
   and by the summable coefficients of the Duhamel part (Lemma S9.2(c)). Laws are then identified through
   Fourier coefficients (PF Lemma 12.1). This needs no maximum principle for $`\Pi_NF`$, no bound of $`\Pi_N`$ on $`C`$
   uniform in $`N`$, no heat-smoothing bound and no Kolmogorov theorem. Remark 9.7 records how to obtain the
   uniform convergence if wanted.
3. **Truncation convention.** Part II uses the truncation $`|n|\lt N`$, $`N`$ dyadic, of the periodic-flow note
   (`modes L N`, `proj L N`), so that `galGibbs`, `truncGibbs`, `map_toGal_truncGibbs`,
   `truncGibbs_tendsto_gibbs` and `ae_tendstoUniformly_proj` are reused unchanged.
4. **$`p`$-range of the reused results of the periodic-flow note.** Used and valid for $`p\gt 1`$ as stated: PF (G), Lemma 6.2 (only its
   Gaussian-density part, `map_toGal_gff`), Lemmas 7.2, 7.3 (`map_toGal_truncGibbs`, `truncGibbs_tendsto_gibbs`,
   both with `1 < p`), 12.1, interface I5. Not used: the NLS Galerkin field and its invariance (`galField`,
   `map_galGibbs_galFlow`, stated with `3 ≤ p`). New for $`p\gt 1`$: Lemma S8.1(d) (Part I Lemma S4.1(a), (b), (d) give S8.1(a)–(c)) and
   Lemma S8.2(a) ($`C^2`$ of $`a\mapsto V(\check a)`$, the analogue of `contDiff_galField`, stated there for `3 ≤ p`).
5. **Inputs from the periodic-flow note.** Theorem S9 uses PF (G) (via `InfiniteVolume.gff_series_converges_ae`), PF
   Lemmas 6.2, 7.2, 7.3, 12.1 and interface I5, all of which are formalized.
6. **$`\nu_N\ne(\Pi_N)_*\mu_L`$**: never used. The invariant law of the Galerkin dynamics is the
   low-mode law of $`\mu_{L,N}`$, and the transfer to $`\mu_L`$ is made on the common field $`\Phi\sim\mathfrak g_L`$ with the
   weights $`\varsigma_N\to\varsigma_L`$ in $`L^1(\mathfrak g_L)`$ (PF Lemma 7.3(b)); the Galerkin data are $`\Pi_N\Phi`$ with the same $`\Phi`$.
7. **The Galerkin noise must be the projection of the continuum noise** (same Brownian modes $`\beta_n`$, $`n\in\mathcal I_N`$);
   this is what makes the Brownian terms cancel in Lemma S9.3. The Galerkin equation is therefore defined from
   the Part I noise, not from an independent finite-dimensional Brownian motion.
8. **The source.** Nothing in the paper was found wrong in the part treated here; the invariance, which the paper
   asserts without proof (Deviation 19), is supplied by Theorem S9 and Corollary S9.6, given the Part I interfaces
   of §II.D. The uses at L981
   and L1072–1073 are exactly of the form of Corollary S9.6; L747 uses it as its one-time input and additionally
   needs path-window stationarity (Part I Proposition S6.4). The paper asserts at L517 that the Langevin equation
   leaves the *tilted* measure $`\nu_L`$ invariant; the formalization does not need this (Deviation 14). Not treated; for the record, §§7–9 use only
   convexity and $`C^2`$ regularity of the potential, which persist for the weight $`1-\beta(p+1)\mathbf 1_{[-1,1]}\gt 0`$, so the
   same argument would apply given a Part I solution theory for that equation. No claim is made.
9. **Conventions off $`C_{{\rm per},L}`$.** The continuum solution map is extended by the constant path off
   $`C_{{\rm per},L}`$ ([R5]), matching Part I's convention $`P^L_t(\varphi_0,\cdot)=\delta_{\varphi_0}`$ there; the extended map is
   $`\mathcal B(C(\mathbb R;\mathbb C))\otimes\mathcal G`$-measurable. Hence Corollary S9.6 is stated for data with values in $`C(\mathbb R;\mathbb C)`$
   (periodic almost surely) without modifying them, and in Lean `Measure.map` is applied to an everywhere defined
   measurable map.
10. **Full Corollary 3.6 versus its fixed-window consequence** (§B.13(ii))
    belongs to Part I §6; Part II is neutral (both versions consume Theorem S9 in the same way).

---

## II.C Formalization notes (Part II)

**Carriers.**
- §7 for a finite index type `ι` and $`E=`$ `ι → ℂ` (covers $`E_N=`$ `GalSpace L N`, `ι = ↥(modes L N)`), with the
  Euclidean quantities written explicitly: $`|a|=`$ `Real.sqrt (galMass L N a)` $`=(\sum_n\|a_n\|^2)^{1/2}`$,
  $`\langle a,b\rangle=`$ `(∑ n, a n * conj (b n)).re`, the gradient defined through this pairing from `fderiv`,
  Lebesgue measure `volume`, refresh law `Measure.pi fun _ ↦ stdComplexGaussian`. Mathlib's `‖·‖` on `ι → ℂ` is
  the *sup* norm, which differs from $`|\cdot|`$ by factors up to $`\sqrt{d_N}`$; it must not appear in (U2)–(U4), Lemmas
  S7.1, S7.5, S7.8 or their constants. Alternative: put §7 on `EuclideanSpace ℂ ι` (`PiLp 2`), where `‖·‖` and
  `inner` are the Euclidean ones, and transport along `WithLp.equiv`; the ODE inputs (`odeFlow_*`,
  `det_fderiv_odeFlow`, `map_withDensity_odeFlow`) are norm-independent (their hypotheses are `ContDiff`,
  `Differentiable`, compact sublevels, `LinearMap.trace`, `IsAddHaarMeasure`).
- Phase space `E × E`, field $`\mathcal J(q,\xi)=(\xi,-\nabla U(q))`$, conserved quantity $`M:=\mathscr H`$ in the PF I5 theorems.
- Path space `C(ℝ≥0, E)` (or `C(ℝ, E)` restricted to $`[0,\infty)`$, as for the main statements). A separate lemma is
  needed: the Borel $`\sigma`$-algebra of `C(ℝ≥0, E)` is generated by the evaluations at rational times, and laws on it
  are determined by finite-dimensional distributions at rational times (SF-D; the analogue of PF SF9 /
  `ContinuousMap.measurable_iff_eval` and of Part I SF5 for this carrier). The solution map $`\mathrm{Lan}_U`$ is
  continuous (Lemma S7.6), so all `Measure.map` statements are of measurable maps (in Lean, `map` of a map that is
  not a.e.-measurable is `0`).
- "Standard Brownian motion on $`E`$" as a predicate on the law plus sure path properties (jointly Gaussian
  coordinates with covariance $`s\wedge t`$, continuity, value $`0`$ at time $`0`$), so that it transfers under the change of
  measure in Corollary S8.7; in Lean this is `InfiniteVolume.Stochastic.IsStdBrownian`.
- Kernels: `ProbabilityTheory.Kernel`, with `Kernel.Invariant` for $`\nu\mathcal Q_\tau=\nu`$ and $`\mu_LP^L_t=\mu_L`$; Theorem S9 is
  stated for Part I's kernel of Proposition S6.3.

**Lean declarations.** §C.4 lists the declarations for §§7–9 as well. §7 uses the finite-dimensional ODE results of
PF interface I5 (`InfiniteVolume.odeFlow_spec`, `InfiniteVolume.det_fderiv_odeFlow`,
`InfiniteVolume.map_withDensity_odeFlow`), and §§8–9 reuse the Lean objects of the periodic-flow note listed in
§II.B, items 3 and 4.

---

## II.D Required from Part I

Part II uses Part I only through the following statements (all for the fixed $`L\gt 0`$ and real $`p\gt 1`$). Items
[R1]–[R3] belong to the noise and linear object (Part I §§1, 3), [R4] to the heat semigroup (§2), [R5] to the
deterministic solution theory and the solution map (§§4, 6). Not needed from Part I: continuous dependence on
$`(\varphi,z)`$ and Lemma S4.6 (stability), the local barrier (§5), the Markov property, restart, stationarity, the
synchronous coupling, Hölder regularity or Gaussian supremum tails of $`z_L`$. *No circularity:* Part I uses Theorem S9
for the stationarity of path windows (Proposition S6.4) and for the marginals of the synchronous coupling
(Proposition S6.6); neither feeds [R1]–[R5], which are proved in Part I without Theorem S9.

*Where Part I supplies them* (§§1–6): [R1] is Definition S1.1 with $`\mathcal G=\mathcal G_\infty`$ of Definition S1.3; [R2] is
Proposition S3.9(a) ($`\beta_n`$ continuous with $`\beta_n(\omega,0)=0`$ for every $`\omega`$); [R3] is Theorem S3.6(a) ($`z_L\in \mathcal Z_L`$ for every
$`\omega`$, $`\sigma(W)`$-measurable) and Proposition S3.9(b) (for each of the countably many $`n`$ almost surely for all $`t`$, which
gives $`\Omega_0\in\sigma(W)`$, both sides being continuous in $`t`$; Part I's coefficients over $`[-\pi L,\pi L)`$ are the $`\widehat f(n)`$
of §II.0); [R4] is Lemma S2.3(a),(b) with $`b=1`$; [R5] is Theorem S4.5(f) with Lemma S6.2(a),(e) (for every
$`\omega`$, which is stronger than needed), together with the extension convention stated in [R5].

**[R1] (noise).** A probability space $`(\Omega,\mathcal F,\mathbb P)`$ carrying an isonormal pair $`W`$ and the sub-$`\sigma`$-algebra
$`\mathcal G=\sigma(W)\vee\mathcal N\subseteq\mathcal F`$, such that all objects in [R2], [R3], [R5] are $`\mathcal G`$-measurable as stated. Initial
data are random elements independent of $`\sigma(W)`$, hence of $`\mathcal G`$; when needed, $`\Omega`$ is extended by a product
factor (as $`\bar\Omega`$ in §9).

**[R2] (Brownian modes).** For each $`n\in\mathbb Z_L`$ a map $`\beta_n:\Omega\times[0,\infty)\to\mathbb C`$ such that, for every
$`\omega`$, $`t\mapsto\beta_n(\omega,t)`$ is continuous with $`\beta_n(\omega,0)=0`$; $`\omega\mapsto\beta_n(\omega,t)`$ is $`\mathcal G`$-measurable for every
$`t`$; and the real processes $`\mathrm{Re}\beta_n,\mathrm{Im}\beta_n`$ ($`n\in\mathbb Z_L`$) are jointly centred Gaussian with
```math
\mathbb E[X(s)X'(t)]=(s\wedge t)\,\mathbf 1_{X=X'}\qquad\text{for }X,X'\in\{\mathrm{Re}\beta_n,\mathrm{Im}\beta_n:n\in\mathbb Z_L\}.
```
(Part I: $`\beta_n`$ is the continuous version of $`t\mapsto\zeta(b_{n,t})`$, $`b_{n,t}=\mathbf 1_{0\lt r\lt t}\mathbf 1_{[-\pi L,\pi L)}(y)\overline{e_n(y)}`$, i.e. the
$`n`$-th Fourier mode of $`\zeta_L`$ integrated over $`[0,t]`$.) The "every $`\omega`$" clauses are used because $`B^{(N)}`$ must be a
standard Brownian motion in the sense of SF-D and $`\mathrm{Lan}_N(a_0,\sqrt2B^{(N)}(\omega))`$ is used for every $`\omega`$.

**[R3] (linear object; Fourier/OU realization).** A map $`z_L:\Omega\to \mathcal Z_L`$ (Part I: the continuous
$`2\pi L`$-periodic fields on $`[0,\infty)\times\mathbb R`$ vanishing at $`t=0`$), $`\mathcal G`$-measurable, and an event $`\Omega_0\in\mathcal G`$ with
$`\mathbb P(\Omega_0)=1`$ such that for every $`\omega\in\Omega_0`$, $`t\ge0`$ and $`n\in\mathbb Z_L`$,
```math
\widehat{z_L(\omega,t,\cdot)}(n)=z_n(\omega,t):=\sqrt2\Big(\beta_n(\omega,t)-\lambda_n\int_0^te^{-\lambda_n(t-s)}\beta_n(\omega,s)\,\mathrm ds\Big)
```
(the OU modes of Part I Proposition S3.9(b), defined for every $`\omega`$).
Its law on $`\mathcal Z_L`$ is Part I's $`\mathfrak z_L`$.

**[R4] (heat semigroup).** $`S(t)=S_1(t)`$, $`t\ge0`$, maps $`C_{{\rm per},L}`$ linearly into itself with $`S(0)=\mathrm{id}`$;
$`\widehat{S(t)f}(n)=e^{-t\lambda_n}\widehat f(n)`$ for all $`f\in C_{{\rm per},L}`$, $`n\in\mathbb Z_L`$, $`t\ge0`$; $`\|S(t)f\|_\infty\le\|f\|_\infty`$; and
$`(t,x)\mapsto(S(t)f)(x)`$ is continuous on $`[0,\infty)\times\mathbb R`$ for every $`f\in C_{{\rm per},L}`$.

**[R5] (mild solutions and the solution map).** The map $`\Psi_L:C_{{\rm per},L}\times \mathcal Z_L\to\mathcal P_L`$ (Part I: the continuous
$`2\pi L`$-periodic-in-$`x`$ fields on $`[0,\infty)\times\mathbb R`$) such that:
(i) $`\Psi_L`$ is continuous; consequently the extended map
$`\Psi(\varphi_0,\omega):=\Psi_L(\varphi_0,z_L(\omega))`$ for $`\varphi_0\in C_{{\rm per},L}`$ and $`\Psi(\varphi_0,\omega)(t,x):=\varphi_0(x)`$ for $`\varphi_0\notin C_{{\rm per},L}`$ is
$`\mathcal B(C(\mathbb R;\mathbb C))\otimes\mathcal G`$-measurable into $`C([0,\infty)\times\mathbb R;\mathbb C)`$ ($`C_{{\rm per},L}`$ is closed; on it, compose the continuous
$`\Psi_L`$ with $`(\varphi_0,\omega)\mapsto(\varphi_0,z_L(\omega))`$, using that Borel sets of a product of Polish spaces form the product
$`\sigma`$-algebra, Part I SF5; off it, $`\varphi_0\mapsto`$ constant path is continuous);
(ii) for every $`\varphi_0\in C_{{\rm per},L}`$ and $`z\in \mathcal Z_L`$, $`\psi:=\Psi_L(\varphi_0,z)`$ satisfies $`\psi(0)=\varphi_0`$ and, for every $`t\ge0`$,
```math
\psi(t)=S(t)\varphi_0+z(t)-\mathcal D_1[F\circ\psi](t),\qquad \mathcal D_1[F\circ\psi](t,x)=\int_0^t\big(S(t-s)F(\psi(s))\big)(x)\,\mathrm ds,
```
where the integrand is continuous on $`[0,t]\times\mathbb R`$ (Part I Lemmas S2.3(a), S2.4). (This is the mild form of
$`\partial_tv=\partial_x^2v-v-F(v+z)`$, $`v(0)=\varphi_0`$, for $`v=\psi-z`$, Part I §4; with $`z=z_L(\omega)`$, $`\psi`$ is the solution of
(measure:eq-psiL) with $`\beta=0`$, tex L518–525.) The extension off $`C_{{\rm per},L}`$ is Part II's convention; it matches
Part I's $`P^L_t(\varphi_0,\cdot)=\delta_{\varphi_0}`$ there (Proposition S6.3) and is irrelevant for data with law $`\mu_L`$ or $`\mathfrak g_L`$.
