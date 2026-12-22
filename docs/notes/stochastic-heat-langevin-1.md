*The stochastic heat (Langevin) equation for $`\beta=0`$ on $`\mathbb T_L`$: construction, Markov property, invariance of $`\mu_L`$, and the stochastic inputs of the coupling*, part 1 of 5. [Contents](stochastic-heat-langevin.md) · [Part 2 →](stochastic-heat-langevin-2.md)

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

---

[Contents](stochastic-heat-langevin.md) · [Part 2 →](stochastic-heat-langevin-2.md)
