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

## 0. Overview

### 0.1 Target theorem

> **Theorem P (periodic flow).** Fix real $`p`$ with $`3\le p\le 5`$ and real $`L\gt 0`$ (constants may
> depend on $`p`$ and $`L`$). Let $`\mathbb T_L=\mathbb R/2\pi L\mathbb Z`$, let $`\mu_L`$ be the Gibbs
> measure of (1.2)–(1.4), viewed as a Borel probability measure on $`C(\mathbb R;\mathbb C)`$
> (compact-open topology) concentrated on continuous $`2\pi L`$-periodic functions. Call
> $`u\in C(\mathbb R\times\mathbb R;\mathbb C)`$ a *periodic solution with datum*
> $`\varphi\in C(\mathbb R;\mathbb C)`$ if $`u(t,x+2\pi L)=u(t,x)`$ for all $`(t,x)`$,
> $`u(0,\cdot)=\varphi`$, and $`i\partial_t u+\partial_x^2u=|u|^{p-1}u`$ holds in the sense of
> distributions on $`\mathbb R\times\mathbb R`$, i.e.
> $`\iint u\,(-i\partial_t\psi+\partial_x^2\psi)=\iint |u|^{p-1}u\,\psi`$ for all
> $`\psi\in C_c^\infty(\mathbb R\times\mathbb R;\mathbb C)`$. Then:
>
> **(U)** for every continuous $`2\pi L`$-periodic $`\varphi`$ there is at most one periodic solution
> with datum $`\varphi`$;
>
> **(E)** there are a Borel set $`A\subseteq C(\mathbb R;\mathbb C)`$ with $`\mu_L(A)=1`$ and a
> Borel-measurable map $`\Phi:C(\mathbb R;\mathbb C)\to C(\mathbb R\times\mathbb R;\mathbb C)`$
> (compact-open topologies) such that $`\Phi(\varphi)`$ is a periodic solution with datum
> $`\varphi`$ for every $`\varphi\in A`$;
>
> **(I)** for every $`t\in\mathbb R`$ (including negative $`t`$), the pushforward of $`\mu_L`$ under
> $`\varphi\mapsto\Phi(\varphi)(t,\cdot)`$ equals $`\mu_L`$.

### 0.2 Strategy

Fix once and for all $`\sigma\in(\tfrac38,\tfrac12)`$ (for definiteness $`\sigma=\tfrac7{16}`$).
All constants below depend only on $`(p,L,\sigma)`$ unless further dependence is displayed.

The free field enters only through the law (G) of its Fourier coefficients (§1.2). Lemma 1.1
derives (G) from the definition of $`\mathfrak g_L`$ in the formalization: it realizes the limit of
the partial sums of (1.3) as a Borel map on the coefficient space, identifies its Fourier coefficients, and
pushes the product measure forward.

1. **$`L^4`$ Strichartz** on $`[0,2\pi L^2]\times\mathbb T_L`$ by Parseval in space-time and the
   two-point count for $`n_1+n_2=a`$, $`n_1^2+n_2^2=b`$ (Lemma 3.1).
2. **$`L^8_tL^\infty_x`$ estimate** with loss $`N^{3/8}`$ on frequency blocks (Lemma 3.2), from the
   $`L^4`$ estimate, the trivial $`L^\infty_tL^2_x`$ bound and two Bernstein inequalities proved
   with Cauchy–Schwarz only (the $`L^4\to L^\infty`$ one by squaring the function, so that no
   kernel estimate is needed). Summing dyadic blocks gives
   $`\|e^{it\partial_x^2}f\|_{L^8_tL^\infty_x(I\times\mathbb T_L)}\lesssim\|f\|_{H^\sigma}`$ for
   $`\sigma\gt 3/8`$ (Lemma 3.3). The positive power of the time length comes from Hölder in time,
   $`\int_I\|u\|_{L^\infty}^{p-1}\le|I|^{1-(p-1)/8}\|u\|_{L^8_tL^\infty_x}^{p-1}`$, which needs only
   $`p\lt 9`$. (The joint-continuity argument of Step 7 additionally uses $`p\le5`$; see the Remark at
   the end of §4.)
3. **Nonlinear estimates in physical space** (Section 4): the difference-quotient
   characterization of $`H^\sigma(\mathbb T_L)`$ (Lemma 2.3) gives
   $`\|F(f)\|_{H^\sigma}\le C\|f\|_{L^\infty}^{p-1}\|f\|_{H^\sigma}`$ from
   $`|F(a)-F(b)|\le p\max(|a|,|b|)^{p-1}|a-b|`$ alone, and a difference estimate from
   $`\|DF(a)-DF(b)\|\le p(p-1)(|a|+|b|)^{p-2}|a-b|`$.
4. **Local theory** (Section 5): Picard iteration in the Banach space
   $`Y(I)=C(I;H^\sigma)\cap L^8(I;C(\mathbb T_L))`$ (Bochner; $`I`$ any nonempty compact interval,
   singletons included), for the full equation and,
   with the same constants, for the Galerkin-truncated equations; existence time
   $`\delta(K)=\min\{1,c_0K^{-\gamma}\}`$ for data of $`H^\sigma`$-norm $`\le K`$; unconditional
   uniqueness in $`Y`$, gluing; a stability estimate between the full and truncated flows whose
   error term $`\|(1-P_N)F(u)\|_{L^1_tH^\sigma}`$ tends to $`0`$ by dominated convergence, so a
   single regularity index $`\sigma`$ suffices; and deterministic convergence of the Galerkin
   solutions to any strong solution (Lemma 5.8).
5. **Bourgain's globalization** (Sections 6–8): Galerkin truncation by the *sharp* projection
   $`P_N`$ onto the modes $`|n|\lt N`$, $`N`$ dyadic; the truncated equation
   $`i\partial_tv+\partial_x^2v=P_N F(v)`$ on $`E_N=P_NL^2`$ is a Hamiltonian ODE, globally
   solvable by mass conservation; Liouville plus conservation of energy and mass give
   invariance of the finite-dimensional Gibbs measures $`\nu_N`$ on $`E_N`$ under the truncated
   flow (Lemma 6.2). The ambient approximating measures
   $`\mu_{L,N}=\mathcal Z_N^{-1}e^{-V(P_N\varphi)}\,\mathrm d\mathfrak g_L`$ on $`C(\mathbb R;\mathbb C)`$
   are *not* invariant under $`\varphi\mapsto\Psi^N_t(P_N\varphi)`$ (this map discards the high
   modes); what is used is that their low-mode marginal $`(P_N)_*\mu_{L,N}`$ equals $`\nu_N`$, which
   is stationary under the truncated flow (Lemma 7.4), and that $`\mu_{L,N}\to\mu_L`$ in total
   variation (Lemma 7.3). Gaussian tails of $`\|\varphi\|_{H^\sigma}`$; Bourgain's iteration then
   gives $`\mu_L`$-a.s. global strong solutions, two-sided in time.
6. **Invariance at the level of Fourier coefficients** (Section 9), proved before and
   independently of any continuity in $`(t,x)`$.
7. **Joint continuity** (Section 10): the strong solution lies only in $`C_tH^\sigma`$,
   $`\sigma\lt 1/2`$. Using the invariance of Step 6, the time-Hölder and space-Lipschitz bounds of
   each dyadic block $`\Delta_k u`$ coming from the coefficient ODE (this is the one place where
   $`p\le5`$ is used), and Borel–Cantelli on space-time grids, we show $`\sum_k\sup_{[-T,T]\times\mathbb T_L}|\Delta_ku|\lt \infty`$ $`\mu_L`$-a.s. This is
   a crude version of the argument of the paper's Section 4 (lines 1248–1314); there is no
   circularity because Step 6 does not use continuity. The resulting continuous function is a
   distributional solution (Proposition 10.3).
8. **Uniqueness (U)** (Section 11) is proved directly in the class of continuous periodic
   solutions: Fourier coefficients are $`C^1`$ in $`t`$, Parseval, the local Lipschitz bound for
   $`F`$ (with the $`L^\infty`$ bound coming from continuity on compacts), Gronwall. It does not
   use the Strichartz class.
9. **Measurability and assembly** (Section 12). Two separate limits are involved. First, the
   Fourier coefficients of the strong solution are limits of the Galerkin coefficients,

   $`\displaystyle \widehat{U(\varphi)(t)}(n)=\lim_{N\to\infty}\widehat{v_N(t)}(n),\qquad v_N(t)=\Psi^N_t(P_N\varphi),`$

   pointwise in $`\varphi\in A_{\rm glob}`$; each $`\varphi\mapsto\widehat{v_N(t)}(n)`$ is continuous, so
   the coefficients are Borel on $`A_{\rm glob}`$ (Corollary 8.2). Second, the evaluations of the
   continuous solution are limits of finite spectral sums formed from these coefficients,

   $`\displaystyle \Phi(\varphi)(t,x)=\lim_{K\to\infty}\sum_{k\le K}\Delta_kU(\varphi)(t,x),\qquad \Delta_kU(\varphi)(t,x)=\sum_{n\in B_k}\widehat{U(\varphi)(t)}(n)\,e_n(x),`$

   pointwise in $`\varphi\in A`$, so each evaluation is Borel on $`A`$ (Lemma 12.2). Extension by
   zero off $`A`$ and the fact that evaluations generate the Borel $`\sigma`$-algebra of
   $`C(\mathbb R^2;\mathbb C)`$ (SF9) give a Borel solution map. The Galerkin flows converge to
   the strong solution only in $`C_tH^\sigma`$ and $`L^8_tC_x`$ (Lemma 5.8); this does not give
   convergence at fixed $`(t,x)`$ or in $`C(\mathbb R^2;\mathbb C)`$, and $`\Phi`$ is *not* claimed to
   be a pointwise limit of the Galerkin flows in $`C(\mathbb R^2;\mathbb C)`$. Finally, laws on
   $`C(\mathbb R;\mathbb C)`$ concentrated on periodic functions are determined by the laws of
   their Fourier coefficients (Lemma 12.1).

### 0.3 List of results

| No. | Content |
|---|---|
| Lemma 1.1 | measurable realization of the free field on the coefficient space; coefficient law (G) |
| Lemma 2.1 | Fourier analysis on $`\mathbb T_L`$: Parseval, uniqueness, coefficient map continuous |
| Lemma 2.2 | $`e^{it\partial_x^2}`$: unitary group on $`H^s`$, periodic in $`t`$ with period $`2\pi L^2`$ |
| Lemma 2.3 | difference-quotient characterization of $`H^\sigma(\mathbb T_L)`$, $`0\lt \sigma\lt 1`$ |
| Lemma 2.4 | Bernstein inequalities $`L^2\to L^\infty`$ and $`L^4\to L^\infty`$ (squaring trick) |
| Lemma 3.1 | $`L^4_{t,x}`$ Strichartz estimate on $`[0,2\pi L^2]\times\mathbb T_L`$ |
| Lemma 3.2 | $`L^8_tL^\infty_x`$ block estimate with loss $`N^{3/8}`$ |
| Lemma 3.3 | $`L^8_tL^\infty_x`$ estimate from $`H^\sigma`$, $`\sigma\gt 3/8`$, for trigonometric polynomials |
| Lemma 3.4 | the space $`Y(I)`$ ($`I`$ nonempty compact, singletons allowed) is a Banach space; restriction, gluing; description as a closed compatibility subspace |
| Lemma 3.5 | free evolution in $`Y(I)`$ |
| Lemma 3.6 | Duhamel operator $`L^1(I;H^\sigma)\to Y(I)`$ |
| Lemma 4.1 | pointwise bounds for $`F`$ and $`DF`$ |
| Lemma 4.2 | fractional chain rule $`\Vert F(f)\Vert _{H^\sigma}\le C_F\Vert f\Vert _\infty^{p-1}\Vert f\Vert _{H^\sigma}`$ |
| Lemma 4.3 | difference estimate in $`H^\sigma`$ |
| Lemma 4.4 | nonlinear estimates in $`L^1(I;H^\sigma)`$ for $`u,v\in Y(I)`$, incl. measurability (explicit representative, finite Fourier projections) |
| Def. 5.1, Prop. 5.2 | strong solutions; local existence by Picard iteration |
| Lemmas 5.3–5.5 | re-centering, unconditional uniqueness in $`Y`$, gluing |
| Lemma 5.6 | coefficient ODE for strong solutions |
| Lemma 5.7 | stability: full versus truncated flow |
| Lemma 5.8 | deterministic convergence of Galerkin solutions |
| Lemma 6.1 | truncated ODE: Hamiltonian form, conservation laws, global flow |
| Lemma 6.2 | Liouville; invariance of the finite-dimensional Gibbs measure $`\nu_N`$ |
| Lemma 7.1 | consequences of (G): Gaussian tails of $`\Vert \varphi\Vert _{H^\sigma}`$ under $`\mathfrak g_L`$, $`\mu_L`$ |
| Lemma 7.2 | Gaussian block bounds; $`\mathfrak g_L`$-a.s. uniform convergence of $`P_N\varphi`$ |
| Lemma 7.3 | truncated Gibbs measures, normalizations, convergence in total variation |
| Lemma 7.4 | stationarity of the truncated low-mode law: $`(\Psi^N_t\circ P_N)_*\mu_{L,N}=(P_N)_*\mu_{L,N}=\nu_N`$ |
| Prop. 8.1 | Bourgain's globalization: the good sets $`G(T,\varepsilon)`$ |
| Cor. 8.2 | the set $`A_{\rm glob}`$ and the global strong solution map $`U`$ |
| Prop. 9.1 | invariance of the Fourier-coefficient laws |
| Cor. 9.2 | tail bounds for the blocks $`\Delta_kU(\varphi)(t,x)`$ and for $`\Vert U(\varphi)(t)\Vert _{H^\sigma}`$ |
| Prop. 10.1 | joint continuity $`\mu_L`$-a.s.; the set $`A`$ and the map $`\Phi`$ |
| Lemma 10.2 | $`C^1`$ coefficient ODE for the continuous representative |
| Prop. 10.3 | $`\Phi(\varphi)`$ is a periodic (distributional) solution |
| Thm. 11.1 | uniqueness (U) |
| Lemma 12.1 | laws on periodic functions are determined by Fourier-coefficient laws |
| Lemma 12.2 | Borel measurability of $`A`$ and $`\Phi`$ |
| §12.3 | proof of Theorem P |
| Cor. 12.3 | flow property and time stationarity (downstream use, not part of Theorem P) |

Logical order: Lemma 1.1 (which uses only SF1, Lemma 2.1(a) and the convergence theorem `InfiniteVolume.gff_series_converges_ae`)
supplies (G) before any use of it in §6–§7; §2 → §3 → §4 → §5; §6 and §7 are independent of §3–§5 (Lemma 5.8 quotes the
global truncated flow of Lemma 6.1); §8 uses §5–§7; §9 uses §5, §7, §8; §10 uses §5, §7, §9;
§11 is independent of everything except §2 and Lemma 4.1; §12 assembles. Sections 13–15 collect
constants, remarks, and formalization notes.

---

## 1. Conventions, the free field, and standard facts

### 1.1 Notation

- $`L\gt 0`$, $`p\in[3,5]`$ and $`\sigma\in(\tfrac38,\tfrac12)`$ are fixed. $`\theta:=1-\tfrac{p-1}8\in[\tfrac12,\tfrac34]`$.
  (For $`3\le p\lt 9`$ one only has $`\theta\in(0,\tfrac34]`$; the lower bound $`\theta\ge\tfrac12`$, i.e.
  $`p\le5`$, is used only in Proposition 10.1, Step 2.)
- $`\mathbb Z_L:=L^{-1}\mathbb Z`$, $`\langle n\rangle:=(1+n^2)^{1/2}`$,
  $`e_n(x):=(2\pi L)^{-1/2}e^{inx}`$ for $`n\in\mathbb Z_L`$. All $`e_n`$ are $`2\pi L`$-periodic.
- Integrals over $`\mathbb T_L`$ are $`\int_0^{2\pi L}\cdot\,\mathrm dx`$ (Lebesgue measure, total
  mass $`2\pi L`$). $`L^q=L^q(\mathbb T_L)`$; $`\|\cdot\|_q`$ its norm; $`\|\cdot\|_\infty`$ is the
  essential supremum (the supremum for continuous functions).
- Fourier coefficients: $`\widehat f(n):=\int_0^{2\pi L}f(x)\overline{e_n(x)}\,\mathrm dx`$ for
  $`f\in L^1(\mathbb T_L)`$.
- $`H^s=H^s(\mathbb T_L)`$, $`s\ge0`$: the $`f\in L^2`$ with
  $`\|f\|_{H^s}^2:=\sum_{n\in\mathbb Z_L}\langle n\rangle^{2s}|\widehat f(n)|^2\lt \infty`$. For
  $`f\in L^2`$ we also write $`\|f\|_{H^s}\in[0,\infty]`$.
- $`C(\mathbb T_L)`$: continuous $`2\pi L`$-periodic functions $`\mathbb R\to\mathbb C`$ with the sup
  norm (a separable Banach space). $`C_{\rm per}\subseteq C(\mathbb R;\mathbb C)`$ denotes the same
  set as a (closed) subset of $`C(\mathbb R;\mathbb C)`$ with the compact-open topology; on
  $`C_{\rm per}`$ the compact-open topology coincides with the sup-norm topology.
- Coefficient map: $`\mathcal F_n(\varphi):=\int_0^{2\pi L}\varphi\,\overline{e_n}\,\mathrm dx`$
  for $`\varphi\in C(\mathbb R;\mathbb C)`$, and
  $`\mathcal F=(\mathcal F_n)_{n\in\mathbb Z_L}:C(\mathbb R;\mathbb C)\to\mathbb C^{\mathbb Z_L}`$
  (product topology). $`\mathcal N_s(\varphi):=\big(\sum_n\langle n\rangle^{2s}|\mathcal F_n(\varphi)|^2\big)^{1/2}\in[0,\infty]`$.
- Dyadic blocks: $`B_0:=\{n\in\mathbb Z_L:|n|\lt 1\}`$, $`B_k:=\{n\in\mathbb Z_L:2^{k-1}\le|n|\lt 2^k\}`$
  for $`k\ge1`$; $`\Delta_k`$ is the Fourier projection onto $`B_k`$:
  $`\Delta_kf:=\sum_{n\in B_k}\widehat f(n)e_n`$. Counting: $`\sharp B_k\le 2^{k+1}(L+1)`$ for all $`k\ge0`$ (for $`k\ge1`$, $`n=m/L`$ with $`2^{k-1}L\le|m|\lt 2^kL`$).
- Truncation: $`N`$ always denotes a dyadic number $`N=2^K`$, $`K\in\mathbb N_0`$;
  $`S_N:=\{n\in\mathbb Z_L:|n|\lt N\}=\bigcup_{k\le K}B_k`$, $`E_N:=\mathrm{span}\{e_n:n\in S_N\}`$
  (finite-dimensional, $`d_N:=\sharp S_N\le 2NL+1`$), $`P_N:=\sum_{k=0}^K\Delta_k`$ the orthogonal
  projection onto $`E_N`$. $`P_N`$ is defined on $`L^1(\mathbb T_L)`$ and on $`C(\mathbb R;\mathbb C)`$
  by $`P_N\varphi:=\sum_{n\in S_N}\mathcal F_n(\varphi)e_n`$. Limits "$`N\to\infty`$" are along
  dyadic $`N`$.
- Linear propagator: $`S(t):=e^{it\partial_x^2}`$, i.e. $`\widehat{S(t)f}(n)=e^{-itn^2}\widehat f(n)`$.
- Nonlinearity: $`F(z):=|z|^{p-1}z`$; potential
  $`V(\varphi):=\frac1{p+1}\int_0^{2\pi L}|\varphi(x)|^{p+1}\,\mathrm dx`$.
- $`C(\mathbb R;\mathbb C)`$, $`C(\mathbb R^2;\mathbb C)`$ carry the compact-open topology, which is
  Polish (complete metric $`d(f,g)=\sum_m2^{-m}\min\{1,\sup_{|y|\le m}|f(y)-g(y)|\}`$, with $`|y|`$ the
  maximum norm on $`\mathbb R^2`$).
- $`\mathbb C^{\mathbb Z}`$ (coefficient space of the definition of $`\mathfrak g_L`$ in the formalization) and $`\mathbb C^{\mathbb Z_L}`$
  carry the product topology and the product $`\sigma`$-algebra; since the index sets are countable
  and $`\mathbb C`$ is second countable, the latter is the Borel $`\sigma`$-algebra of the former.

### 1.2 The Gaussian free field and the Gibbs measure

All later sections use the free field only through the following property of its Fourier
coefficients.

> **(G) Coefficient law.** $`\mathfrak g_L`$ is a Borel probability measure on $`C(\mathbb R;\mathbb C)`$
> with $`\mathfrak g_L(C_{\rm per})=1`$ such that, under $`\mathfrak g_L`$, the random variables
> $`\gamma_n:=\langle n\rangle\mathcal F_n(\varphi)`$, $`n\in\mathbb Z_L`$, are independent and each
> $`\gamma_n`$ is a standard complex Gaussian ($`\mathrm{Re}\gamma_n`$, $`\mathrm{Im}\gamma_n`$
> independent $`N(0,1)`$; so $`\mathbb E|\gamma_n|^2=2`$).

In the formalization, $`\mathfrak g_L`$ is the measure `gff L` (`InfiniteVolume.gff`,
[`Frozen/Defs/Gff.lean`](../../InfiniteVolume/Frozen/Defs/Gff.lean); source (1.3), tex lines 73–76; Deviation 1). Write $`\mathbb P:=`$ `Measure.infinitePi (fun _ : ℤ ↦ stdComplexGaussian)`
on $`\mathbb C^{\mathbb Z}`$, where `stdComplexGaussian` is the law of $`X+iY`$ with $`X,Y`$ independent
$`N(0,1)`$ (source line 76), and
```math
S_m(g):=\texttt{gffPartialSum}\ L\ g\ (2^m),\qquad
S_m(g)(x)=(2\pi L)^{-1/2}\sum_{|k|\le2^m}\frac{g_k}{\langle k/L\rangle}e^{i(k/L)x}
=\sum_{|k|\le2^m}\frac{g_k}{\langle k/L\rangle}\,e_{k/L}(x)\qquad(g\in\mathbb C^{\mathbb Z},\ m\ge0).
```
Then `gff L` is the pushforward of $`\mathbb P`$ under $`g\mapsto\lim_m S_m(g)`$, where the limit is
Lean's `limUnder atTop` (a junk value where the sequence does not converge). Two facts about this
definition are needed, and neither follows from the definition alone: the limit exists
$`\mathbb P`$-a.s., and the pushforward is the law of a *measurable* realization of the limit (in
Lean, `Measure.map` of a map that is not almost everywhere measurable is the zero measure).
Lemma 1.1 supplies both and derives (G).

**Lemma 1.1 (measurable realization of the free field; coefficient law).** Let $`L\gt 0`$ and let $`d`$
be the complete metric on $`C(\mathbb R;\mathbb C)`$ from §1.1.

(a) Each $`S_m:\mathbb C^{\mathbb Z}\to C(\mathbb R;\mathbb C)`$ is continuous, hence Borel, and
$`S_m(g)\in C_{\rm per}`$ for every $`g`$.

(b) The set
```math
B_{\rm cv}:=\{g:(S_m(g))_{m\ge0}\text{ is }d\text{-Cauchy}\}=\bigcap_{j\ge1}\bigcup_{M\ge0}\bigcap_{m,m'\ge M}\{g:d(S_m(g),S_{m'}(g))\le1/j\}
```
is Borel. Put $`W(g):=\lim_mS_m(g)`$ for $`g\in B_{\rm cv}`$ and $`W(g):=0`$ for $`g\notin B_{\rm cv}`$. Then
$`W:\mathbb C^{\mathbb Z}\to C(\mathbb R;\mathbb C)`$ is Borel and $`W(g)\in C_{\rm per}`$ for every $`g`$.

(c) For every $`k\in\mathbb Z`$ and $`g\in B_{\rm cv}`$: $`\mathcal F_{k/L}(W(g))=g_k/\langle k/L\rangle`$.

(d) If $`\mathbb P(B_{\rm cv})=1`$, then (G) holds for $`W_*\mathbb P`$: it is a Borel probability measure with
$`W_*\mathbb P(C_{\rm per})=1`$, and the law of $`\Gamma(\varphi):=(\langle k/L\rangle\mathcal F_{k/L}(\varphi))_{k\in\mathbb Z}`$
under $`W_*\mathbb P`$ is $`\mathbb P`$.

(e) $`\mathbb P(B_{\rm cv})=1`$, and `gff L` $`=W_*\mathbb P`$. Hence (G) holds for $`\mathfrak g_L=`$ `gff L`.

*Proof.* (a) $`S_m(g)`$ depends linearly on the finitely many coordinates $`g_k`$, $`|k|\le2^m`$, and
$`\sup_{x\in\mathbb R}|S_m(g)(x)-S_m(g')(x)|\le(2\pi L)^{-1/2}\sum_{|k|\le2^m}|g_k-g'_k|`$; so $`S_m`$ is
continuous from the product topology even into the sup-norm topology, a fortiori into the
compact-open topology. Its Borel measurability is with respect to the product $`\sigma`$-algebra
on which $`\mathbb P`$ lives (§1.1). Each $`e_{k/L}`$ is $`2\pi L`$-periodic because
$`(k/L)\cdot2\pi L=2\pi k`$.

(b) $`g\mapsto d(S_m(g),S_{m'}(g))`$ is continuous, so $`B_{\rm cv}`$ is Borel. Since $`d`$ is complete, the limit
$`W(g)`$ exists for $`g\in B_{\rm cv}`$. Let $`W_m(g):=S_m(g)`$ for $`g\in B_{\rm cv}`$ and $`W_m(g):=0`$ otherwise; each
$`W_m`$ is Borel, and $`W_m\to W`$ pointwise on $`\mathbb C^{\mathbb Z}`$. A pointwise limit of Borel
maps into a metrizable space is Borel. Convergence in $`d`$ implies pointwise convergence, and a
pointwise limit of $`2\pi L`$-periodic functions is $`2\pi L`$-periodic; so is $`0`$.

(c) By SF1, $`\mathcal F_{k/L}(e_{j/L})=\delta_{jk}`$ for $`j,k\in\mathbb Z`$. Hence
$`\mathcal F_{k/L}(S_m(g))=g_k/\langle k/L\rangle`$ as soon as $`2^m\ge|k|`$; this is where the
cutoff $`|j|\le2^m`$ (`Finset.Icc (-2^m) (2^m)`) enters. $`\mathcal F_{k/L}`$ is continuous on
$`C(\mathbb R;\mathbb C)`$ (Lemma 2.1(a)), so for $`g\in B_{\rm cv}`$,
$`\mathcal F_{k/L}(W(g))=\lim_m\mathcal F_{k/L}(S_m(g))=g_k/\langle k/L\rangle`$.

(d) $`W`$ is Borel, so $`W_*\mathbb P`$ is a Borel probability measure, and
$`W_*\mathbb P(C_{\rm per})=\mathbb P(W^{-1}(C_{\rm per}))=\mathbb P(\mathbb C^{\mathbb Z})=1`$ by (b)
($`C_{\rm per}`$ is closed). $`\Gamma:C(\mathbb R;\mathbb C)\to\mathbb C^{\mathbb Z}`$ is continuous
(Lemma 2.1(a)), hence Borel, and $`\Gamma\circ W=\mathrm{id}`$ on $`B_{\rm cv}`$ by (c). So
$`\Gamma_*(W_*\mathbb P)=(\Gamma\circ W)_*\mathbb P=\mathbb P`$. Under $`\mathbb P`$ the coordinates are
independent, each with law `stdComplexGaussian` (marginals and independence of
`Measure.infinitePi`). With $`\gamma_{k/L}=\Gamma_k`$ this is (G).

(e) By the theorem `InfiniteVolume.gff_series_converges_ae`, for $`\mathbb P`$-a.e. $`g`$ the sequence $`(S_m(g))`$ converges in $`C(\mathbb R;\mathbb C)`$, hence
is $`d`$-Cauchy, i.e. $`g\in B_{\rm cv}`$; as $`B_{\rm cv}`$ is Borel, $`\mathbb P(B_{\rm cv})=1`$. For $`g\in B_{\rm cv}`$ the limit is unique
($`C(\mathbb R;\mathbb C)`$ is Hausdorff), so `limUnder` returns $`W(g)`$: the map in the definition of
`gff L` agrees with the Borel map $`W`$ on $`B_{\rm cv}`$, hence $`\mathbb P`$-a.e. Pushforwards under
$`\mathbb P`$-a.e. equal maps coincide when one of them is measurable (`Measure.map_congr`), so
`gff L` $`=W_*\mathbb P`$. Now apply (d). $`\square`$

*Relation to the characterization theorem.* The identification `gff L` $`=W_*\mathbb P`$ in (e) also
follows from the characterization theorem of the free field, `InfiniteVolume.gff_characterization`
([`Frozen/GFF/Characterization.lean`](../../InfiniteVolume/Frozen/GFF/Characterization.lean)): its
part (2), applied to $`\Omega=\mathbb C^{\mathbb Z}`$, $`\mathbb P`$, the coordinate maps $`g\mapsto g_k`$ and
$`F=W`$, states that the law of the almost-sure limit is `gff L`; its part (1) gives the same after
identifying its $`F`$ with $`W`$ almost surely (uniqueness of limits). The short direct argument above
shows that nothing beyond `Measure.map_congr` is involved. The almost-sure convergence
$`\mathbb P(B_{\rm cv})=1`$ comes from `gff_series_converges_ae`; parts (a)–(d) are proved here.

*Two cutoffs.* The partial sums of (1.3) in the formalization use the cutoff $`|k|\le2^m`$, i.e. $`|n|\le2^m/L`$; the
truncations of this document are $`P_N`$, $`N=2^K`$, onto $`|n|\lt N`$ (§1.1). These are different, and
they are never compared directly: Lemma 1.1(c) identifies the coefficients using this
cutoff, and the almost-sure uniform convergence $`P_N\varphi\to\varphi`$ of the document's own
partial sums is proved afterwards from (G) alone (Lemma 7.2).

The Gibbs measure (1.4) (tex line 78) is $`\mathrm d\mu_L=\mathcal Z_L^{-1}e^{-V(\varphi)}\,\mathrm d\mathfrak g_L`$ with
$`\mathcal Z_L:=\int e^{-V}\,\mathrm d\mathfrak g_L`$. Since $`V`$ is finite and continuous on
$`C(\mathbb R;\mathbb C)`$ (it depends only on $`\varphi|_{[0,2\pi L]}`$), $`e^{-V}\in(0,1]`$ everywhere, so
$`\mathcal Z_L\in(0,1]`$ and the density lies in $`(0,\mathcal Z_L^{-1}]`$. Consequently
$`\mu_L(B)\le\mathcal Z_L^{-1}\mathfrak g_L(B)`$ for every Borel $`B`$, $`\mu_L(C_{\rm per})=1`$, and
$`\mu_L\ll\mathfrak g_L\ll\mu_L`$. $`\mathcal Z_L`$ depends only on $`(p,L)`$. (In the formalization $`\mu_L`$ is
`InfiniteVolume.gibbs p L`, the tilt of `gff L` by $`-`$`gibbsPotential p L` $`=-V`$; the theorem
`InfiniteVolume.gibbs_characterization` states exactly this density form; Deviation 2.)

### 1.3 Standard facts used

Each item is used as a black box. For each we give a reference; where the cited statement is
more general than, or formulated differently from, the use here, the reduction is stated
explicitly, or a complete elementary proof is given. Bibliographic locations that were not
independently checked are marked as such.

- **SF1 (Fourier series on $`\mathbb T_L`$).** $`\{e_n\}_{n\in\mathbb Z_L}`$ is an orthonormal basis
  of $`L^2(\mathbb T_L)`$: $`\|f\|_2^2=\sum_n|\widehat f(n)|^2`$ and
  $`\int_0^{2\pi L}f\overline g=\sum_n\widehat f(n)\overline{\widehat g(n)}`$ (Parseval), with
  $`f=\sum_n\widehat f(n)e_n`$ in $`L^2`$. Hence two continuous periodic functions with the same
  Fourier coefficients are equal. Reference: Katznelson, *An Introduction to Harmonic
  Analysis*, Ch. I, for $`2\pi`$-periodic functions and the normalized measure $`\mathrm dy/2\pi`$.
  Reduction: for $`f`$ on $`\mathbb T_L`$ put $`f_L(y):=f(Ly)`$; then
  $`\widehat f(k/L)=(2\pi L)^{1/2}\,\widehat{f_L}^{\,\rm Kat}(k)`$ for $`k\in\mathbb Z`$, and
  $`\int_0^{2\pi L}|f|^2\,\mathrm dx=2\pi L\cdot\frac1{2\pi}\int_0^{2\pi}|f_L|^2\,\mathrm dy`$; so Parseval's
  identity and completeness for $`f_L`$ give the statements above.
  Bilinear form used below: $`\int_0^{2\pi L}fg=\sum_n\widehat f(n)\widehat g(-n)`$, which follows
  from Parseval applied to $`f`$ and $`\overline g`$, since $`\widehat{\overline g}(n)=\overline{\widehat g(-n)}`$.
- **SF2 (Bochner integral).** For a separable Banach space $`X`$ and a bounded interval $`I`$ with
  Lebesgue measure: continuous images and pointwise limits (in $`X`$) of strongly measurable
  functions are strongly measurable; a finite sum $`\sum_jc_j(s)x_j`$ with measurable scalar
  functions $`c_j`$ and fixed $`x_j\in X`$ is strongly measurable; Bochner integrable $`=`$ strongly
  measurable with integrable norm; $`\|\int G\|\le\int\|G\|`$; bounded linear operators commute with
  the integral; simple functions with values in a dense subset are dense in $`L^q(I;X)`$,
  $`1\le q\lt \infty`$; dominated convergence; $`L^q(I;X)`$ is complete and every convergent sequence has
  an a.e. convergent subsequence; $`t\mapsto\int_{t_0}^tG`$ is continuous. Elements of $`L^q(I;X)`$ are
  equivalence classes; whenever a pointwise statement is needed, an everywhere defined strongly
  measurable representative is fixed explicitly (as in Lemma 4.4(a)). Pettis's measurability
  theorem is not used. Reference: Hytönen–van Neerven–Veraar–Weis, *Analysis in Banach
  Spaces I*, Ch. 1 (§1.1 strong measurability, §1.2 the Bochner integral and Bochner spaces);
  the locations of the individual statements within the chapter were not independently checked.
- **SF3 (Minkowski's integral inequality).** For $`k:I\times I\to[0,\infty]`$ measurable and
  $`1\le q\lt \infty`$: $`\big\|\int_I k(\cdot,s)\,\mathrm ds\big\|_{L^q(I)}\le\int_I\|k(\cdot,s)\|_{L^q(I)}\,\mathrm ds`$.
  Reference: Folland, *Real Analysis* (2nd ed.), Thm. 6.19, stated for $`\sigma`$-finite measure
  spaces; a bounded interval with Lebesgue measure is one.
- **SF4 (ODE).** Let $`X:\mathbb R^d\to\mathbb R^d`$ be locally Lipschitz.
  (i) Local existence and uniqueness (Picard–Lindelöf).
  (ii) A maximal solution that stays in a compact set is global.
  (iii) If all maximal solutions are global, the flow $`(t,a)\mapsto\Psi_t(a)`$ is continuous on
  $`\mathbb R\times\mathbb R^d`$, $`\Psi_0=\mathrm{id}`$ and $`\Psi_{t+s}=\Psi_t\circ\Psi_s`$; hence each $`\Psi_t`$
  is a homeomorphism with inverse $`\Psi_{-t}`$.
  (iv) If $`X\in C^1`$, then each $`\Psi_t`$ is $`C^1`$ (hence, by (iii), a $`C^1`$-diffeomorphism with
  inverse $`\Psi_{-t}`$), and $`Y(t):=D\Psi_t(a)`$ solves the variational equation
  $`\dot Y=DX(\Psi_t(a))\,Y`$, $`Y(0)=\mathrm I`$.
  (v) (Liouville's formula for linear systems.) If $`A:\mathbb R\to\mathbb R^{d\times d}`$ is continuous
  and $`\dot Y=A(t)Y`$, then $`\frac{\mathrm d}{\mathrm dt}\det Y(t)=\mathrm{tr}A(t)\,\det Y(t)`$.
  Reduction for the use in Lemma 6.1(d): by (iv) and (v) with $`A(t)=DX(\Psi_t(a))`$ and
  $`\mathrm{tr}DX=\mathrm{div}X`$, the function $`J(t,a):=\det D\Psi_t(a)`$ satisfies
  $`\partial_tJ=(\mathrm{div}X)(\Psi_t(a))\,J`$ and $`J(0,a)=1`$.
  References: Teschl, *Ordinary Differential Equations and Dynamical Systems*: Chapter 2 for
  (i) and for continuous and differentiable dependence on initial conditions, including the
  variational equation (iv); Corollary 2.15 for (ii); Theorem 6.1 for the flow of an autonomous
  system (iii); Lemma 3.11 for (v). (The Chapter 2 references are
  chapter-level.) Hartman, *Ordinary Differential
  Equations*, Ch. II, IV, V treats the same material; those chapter references were not
  independently checked.
- **SF5 (change of variables).** For a $`C^1`$ diffeomorphism $`\Psi`$ of $`\mathbb R^d`$ and Borel
  $`h\ge0`$: $`\int h(\Psi(a))|\det D\Psi(a)|\,\mathrm da=\int h(b)\,\mathrm db`$. Reference: Rudin,
  *Real and Complex Analysis* (3rd ed.), Thm. 7.26, specialized to a global $`C^1`$ diffeomorphism
  (Rudin's $`X=V=\mathbb R^d`$ and $`T=\Psi`$, injective and differentiable everywhere; the exceptional
  set is empty and $`T(X)=\mathbb R^d`$).
- **SF6 (Gaussian facts).** $`N(0,v)`$ is the centred real Gaussian of variance $`v`$; a standard
  complex Gaussian is $`X+iY`$ with $`X,Y`$ independent $`N(0,1)`$ (`InfiniteVolume.stdComplexGaussian`).
  (a) If $`X\sim N(0,v)`$ then $`\mathbb P(|X|\gt \lambda)\le2e^{-\lambda^2/(2v)}`$.
  (b) For independent standard complex Gaussians $`\gamma_j`$ and $`c_j\in\mathbb C`$, the real and
  imaginary parts of $`\sum_jc_j\gamma_j`$ (finite sum) are centred real Gaussians, each with
  variance $`\sum_j|c_j|^2`$. (c) For a standard complex Gaussian $`\gamma`$ and $`s\lt \tfrac12`$:
  $`\mathbb Ee^{s|\gamma|^2}=(1-2s)^{-1}`$. (d) The law of a standard complex Gaussian has density
  $`(2\pi)^{-1}e^{-|z|^2/2}`$ on $`\mathbb C\cong\mathbb R^2`$. All elementary.
- **SF7 (Borel–Cantelli; reverse Fatou for sets).** For a probability measure,
  $`\sum_k\mathbb P(E_k)\lt \infty`$ implies $`\mathbb P(\limsup_k E_k)=0`$ (countable subadditivity applied
  to $`\bigcup_{k\ge m}E_k`$); and
  $`\mathbb P(\limsup_kG_k)=\lim_m\mathbb P(\bigcup_{k\ge m}G_k)\ge\limsup_k\mathbb P(G_k)`$ (continuity from
  above, which uses that the measure is finite).
- **SF8 (laws on products).** Two probability measures $`\rho_1,\rho_2`$ on $`\mathbb C^{\mathbb Z_L}`$
  (product $`\sigma`$-algebra, which is the Borel $`\sigma`$-algebra, §1.1) that give the same value to
  $`\int f(a_J)`$ for all finite $`J\subseteq\mathbb Z_L`$ and bounded continuous $`f:\mathbb C^J\to\mathbb R`$
  are equal. Reference: the uniqueness theorem for measures that agree on a generating
  $`\pi`$-system (Billingsley, *Probability and Measure*, Thm. 3.3). That theorem alone is not the
  statement used; the reduction is:
  (1) Fix a finite $`J`$ and let $`\rho_i^J`$ be the law of $`a_J`$ under $`\rho_i`$. For open
  $`O\subsetneq\mathbb C^J`$ the bounded continuous functions
  $`f_m(z):=\min\{1,m\mathrm{dist}(z,O^c)\}`$ increase to $`\mathbf 1_O`$, so
  $`\rho_1^J(O)=\rho_2^J(O)`$ by monotone convergence (trivially also for $`O=\mathbb C^J`$). The open
  sets form a $`\pi`$-system generating the Borel sets of $`\mathbb C^J`$, so $`\rho_1^J=\rho_2^J`$ by
  the uniqueness theorem.
  (2) The cylinder sets $`\{a:a_J\in B\}`$, $`J`$ finite and $`B\subseteq\mathbb C^J`$ Borel, form a
  $`\pi`$-system (intersect two cylinders over $`J\cup J'`$) generating the product $`\sigma`$-algebra,
  and $`\rho_1,\rho_2`$ agree on it by (1). By the uniqueness theorem, $`\rho_1=\rho_2`$.
- **SF9 (Borel σ-algebras of $`C(X;\mathbb C)`$).** For $`X=\mathbb R`$ or $`\mathbb R^2`$, the Borel
  $`\sigma`$-algebra of $`C(X;\mathbb C)`$ (compact-open) is generated by the evaluations
  $`f\mapsto f(y)`$, $`y\in X`$. Proof: evaluations are continuous; conversely, with
  $`K_m=[-m,m]^{\dim X}`$ and $`Q`$ a countable dense subset of $`X`$,
  $`\sup_{K_m}|f-g|=\sup_{K_m\cap Q}|f-g|`$ is measurable for the evaluation $`\sigma`$-algebra,
  hence so are the open balls of the metric of §1.1; the space is separable metric, so every
  open set is a countable union of balls. (Billingsley, *Convergence of Probability Measures*,
  treats $`C[0,1]`$ in the same way; the exact example number was not independently checked, and
  the proof given here does not depend on it.)
- **SF10 (Gronwall).** If $`e\ge0`$ is continuous on $`[0,\tau]`$, $`a\ge0`$ is a constant and
  $`e(t)\le a\int_0^te`$ for all $`t\in[0,\tau]`$, then $`e\equiv0`$ on $`[0,\tau]`$. Proof: $`E(t):=\int_0^te`$
  is $`C^1`$ with $`E'=e\le aE`$ and $`E(0)=0`$, so $`(e^{-at}E)'\le0`$, whence $`0\le E\le0`$ and
  $`e\le aE=0`$.
- **SF11 (du Bois-Reymond).** If $`a,g\in C(\mathbb R;\mathbb C)`$ and $`\int a\vartheta'=-\int g\vartheta`$
  for all real $`\vartheta\in C_c^\infty(\mathbb R)`$, then $`a\in C^1`$ and $`a'=g`$.
  *Proof (elementary).* Put $`b:=a-\int_0^\cdot g`$, a continuous function. Since $`\int_0^\cdot g`$ is
  $`C^1`$ with derivative $`g`$, integration by parts gives $`\int(\int_0^\cdot g)\vartheta'=-\int g\vartheta`$,
  hence $`\int b\vartheta'=0`$ for every $`\vartheta`$. Every $`\chi\in C_c^\infty(\mathbb R)`$ with
  $`\int\chi=0`$ is the derivative of $`x\mapsto\int_{-\infty}^x\chi`$, which is smooth and compactly
  supported. Fix $`\vartheta_0\in C_c^\infty(\mathbb R)`$ with $`\int\vartheta_0=1`$ and put
  $`c:=\int b\vartheta_0`$. For every $`\chi\in C_c^\infty(\mathbb R)`$, $`\chi-(\int\chi)\vartheta_0`$ has
  integral zero, so $`\int b\chi=c\int\chi`$, i.e. $`\int(b-c)\chi=0`$. Thus $`b-c`$ is the zero
  distribution and, being continuous, the zero function (if, say, $`\mathrm{Re}(b-c)\gt 0`$ near
  some point, test with a nonnegative bump there). So $`a=c+\int_0^\cdot g\in C^1`$ and $`a'=g`$.
  Complex values are handled by real and imaginary parts, the test functions being real.
  (Hörmander, *The Analysis of Linear Partial Differential Operators I*, §3.1, has the general
  statement that a distribution with vanishing derivative is constant; that location was not
  independently checked, and the proof above does not use it.)
- **SF12 (partition of unity).** There is $`\chi\in C_c^\infty(\mathbb R;[0,1])`$ with
  $`\sum_{m\in\mathbb Z}\chi(x+2\pi Lm)=1`$ for all $`x`$: take $`\chi_0\in C_c^\infty`$, $`\chi_0\ge0`$,
  $`\chi_0\gt 0`$ on $`[0,2\pi L]`$, and $`\chi:=\chi_0/\sum_m\chi_0(\cdot+2\pi Lm)`$. The defining sum is
  locally finite, hence smooth; it is periodic and positive (every $`x`$ has a translate in
  $`[0,2\pi L]`$); and $`0\le\chi\le1`$ because $`\chi_0`$ is one of the nonnegative terms of the sum.
- **SF13 (mean value inequality).** If $`G`$ is $`C^1`$ on an open set containing the segment
  $`[a,b]\subseteq\mathbb R^d`$, then $`\|G(a)-G(b)\|\le\sup_{[a,b]}\|DG\|\,|a-b|`$.

Not used anywhere: Fernique's theorem, Prokhorov, Skorokhod, Brascamp–Lieb, Lusin–Souslin,
Pettis's measurability theorem, $`X^{s,b}`$ spaces, Sobolev embedding, Littlewood–Paley theory
with smooth cutoffs.

---

## 2. Harmonic analysis on $`\mathbb T_L`$

**Lemma 2.1.** (a) Each $`\mathcal F_n:C(\mathbb R;\mathbb C)\to\mathbb C`$ is continuous and
linear; $`\mathcal N_s:C(\mathbb R;\mathbb C)\to[0,\infty]`$ is lower semicontinuous, hence Borel.
(b) $`P_N:C(\mathbb R;\mathbb C)\to E_N`$ is continuous. (c) $`\widehat{f(\cdot+h)}(n)=e^{inh}\widehat f(n)`$
for periodic $`f\in L^2`$. (d) If $`\widehat f`$ is supported in a finite set $`S`$, then
$`f(x)=\sum_{n\in S}\widehat f(n)e_n(x)`$ for a.e. $`x`$; the right side is smooth, with
$`\partial_x`$ acting as multiplication of the coefficients by $`in`$. We always use this
continuous representative.

*Proof.* (a) $`|\mathcal F_n(\varphi)-\mathcal F_n(\psi)|\le(2\pi L)^{1/2}\sup_{[0,2\pi L]}|\varphi-\psi|`$.
$`\mathcal N_s`$ is the supremum over finite $`S`$ of the continuous maps
$`\varphi\mapsto(\sum_{n\in S}\langle n\rangle^{2s}|\mathcal F_n(\varphi)|^2)^{1/2}`$. (b) Finitely
many coordinates, each continuous. (c) Substitution and periodicity. (d) SF1. $`\square`$

**Lemma 2.2.** (a) $`S(t)`$ is unitary on every $`H^s`$, $`S(t)S(t')=S(t+t')`$, and $`t\mapsto S(t)f`$
is continuous into $`H^s`$ for $`f\in H^s`$. (b) $`S(t)`$ commutes with $`P_N`$ and $`\Delta_k`$ and maps
$`E_N`$ to itself. (c) For $`f\in E_N`$, $`S(t)f(x)=\sum_{n\in S_N}e^{-itn^2}\widehat f(n)e_n(x)`$ is
a smooth function of $`(t,x)`$. (d) $`S(t+2\pi L^2)=S(t)`$.

*Proof.* (a) $`|e^{-itn^2}|=1`$; continuity by dominated convergence in the weighted $`\ell^2`$.
(b) Diagonal multipliers commute. (c) Finite sum. (d) $`n\in\mathbb Z_L`$ gives $`L^2n^2\in\mathbb Z`$,
so $`e^{-i(t+2\pi L^2)n^2}=e^{-itn^2}`$. $`\square`$

**Lemma 2.3 (difference quotients).** Let $`0\lt s\lt 1`$. For periodic $`f\in L^2`$ put
```math
[f]_s^2:=\int_{-\pi L}^{\pi L}\int_0^{2\pi L}|f(x+h)-f(x)|^2\,\mathrm dx\,\frac{\mathrm dh}{|h|^{1+2s}}\in[0,\infty].
```
There are $`0\lt c_1(s)\le c_2(s)\lt \infty`$, independent of $`L`$, with
```math
\|f\|_{H^s}^2\le\|f\|_2^2+c_1^{-1}[f]_s^2,\qquad [f]_s^2\le c_2\|f\|_{H^s}^2 .
```
In particular a periodic $`f\in L^2`$ lies in $`H^s`$ iff $`[f]_s\lt \infty`$.

*Proof.* By Tonelli, Lemma 2.1(c) and SF1,
$`[f]_s^2=\sum_n w(n)|\widehat f(n)|^2`$ with
$`w(n):=\int_{-\pi L}^{\pi L}|e^{inh}-1|^2|h|^{-1-2s}\,\mathrm dh`$. Clearly $`w(0)=0`$. For
$`n\ne0`$ substitute $`y=nh`$:
$`w(n)=|n|^{2s}\int_{|y|\le\pi L|n|}|e^{iy}-1|^2|y|^{-1-2s}\,\mathrm dy`$. Since $`|n|\ge1/L`$,
the domain contains $`[-\pi,\pi]`$, so $`w(n)\ge c_1|n|^{2s}`$ with
$`c_1:=\int_{-\pi}^{\pi}|e^{iy}-1|^2|y|^{-1-2s}\mathrm dy\gt 0`$, and
$`w(n)\le c_2|n|^{2s}`$ with $`c_2:=\int_{\mathbb R}4\sin^2(y/2)|y|^{-1-2s}\mathrm dy\lt \infty`$
(the integrand is $`\le|y|^{1-2s}`$ near $`0`$ and $`\le4|y|^{-1-2s}`$ at infinity). Finally
$`|n|^{2s}\le\langle n\rangle^{2s}\le1+|n|^{2s}`$ (subadditivity of $`r\mapsto r^s`$ on $`[0,\infty)`$). $`\square`$

**Lemma 2.4 (Bernstein by Cauchy–Schwarz).** Let $`f`$ have Fourier support in a finite set
$`S\subseteq\{n\in\mathbb Z_L:|n|\lt M\}`$, $`M\ge1`$. Then
```math
\|f\|_\infty\le(2\pi L)^{-1/2}(\sharp S)^{1/2}\|f\|_2,\qquad
\|f\|_\infty^4\le(2\pi L)^{-1}(4ML+1)\,\|f\|_4^4,\qquad
\|\partial_xf\|_\infty\le M(2\pi L)^{-1/2}(\sharp S)^{1/2}\|f\|_2 .
```

*Proof.* By Lemma 2.1(d), $`|f(x)|\le(2\pi L)^{-1/2}\sum_{n\in S}|\widehat f(n)|`$; apply
Cauchy–Schwarz and SF1. The third bound is the same with the extra factor $`|n|\lt M`$. For the
second, $`f^2=\sum_{n_1,n_2\in S}\widehat f(n_1)\widehat f(n_2)e_{n_1}e_{n_2}`$ and
$`e_{n_1}e_{n_2}=(2\pi L)^{-1/2}e_{n_1+n_2}`$, so $`f^2`$ has Fourier support in
$`S+S\subseteq\{|m|\lt 2M\}`$, a set of at most $`4ML+1`$ points of $`\mathbb Z_L`$. The first bound
applied to $`f^2`$ gives $`\|f\|_\infty^2=\|f^2\|_\infty\le(2\pi L)^{-1/2}(4ML+1)^{1/2}\|f^2\|_2`$,
and $`\|f^2\|_2=\|f\|_4^2`$. $`\square`$

---

## 3. Strichartz estimates and the space $`Y(I)`$

### 3.1 Linear estimates for trigonometric polynomials

**Lemma 3.1 ($`L^4`$ Strichartz).** For every $`f\in L^2(\mathbb T_L)`$ with finite Fourier support,
```math
\int_0^{2\pi L^2}\!\!\int_0^{2\pi L}|S(t)f(x)|^4\,\mathrm dx\,\mathrm dt\le 2L\,\|f\|_2^4 .
```

*Proof.* Let $`a_n:=\widehat f(n)`$, supported in a finite $`S`$. By Lemma 2.2(c),
$`S(t)f(x)=(2\pi L)^{-1/2}\sum_{n\in S}a_ne^{i(nx-n^2t)}`$, hence
```math
(S(t)f)^2(x)=(2\pi L)^{-1}\sum_{(m,\ell)}c_{m,\ell}\,e^{i(mx-\ell t)},\qquad
c_{m,\ell}:=\sum_{\substack{n_1,n_2\in S\\ n_1+n_2=m,\ n_1^2+n_2^2=\ell}}a_{n_1}a_{n_2},
```
a finite sum over $`(m,\ell)\in\mathbb Z_L\times L^{-2}\mathbb Z`$ (note $`n_1^2+n_2^2\in L^{-2}\mathbb Z`$).
For $`(m,\ell)\ne(m',\ell')`$ in $`\mathbb Z_L\times L^{-2}\mathbb Z`$,
$`\int_0^{2\pi L^2}\int_0^{2\pi L}e^{i((m-m')x-(\ell-\ell')t)}\,\mathrm dx\,\mathrm dt=0`$, because
$`(m-m')2\pi L\in2\pi\mathbb Z`$ and $`(\ell-\ell')2\pi L^2\in2\pi\mathbb Z`$ and at least one of
the two differences is nonzero; for $`(m,\ell)=(m',\ell')`$ the integral is $`4\pi^2L^3`$. Hence
```math
\iint|S(t)f|^4=\iint|(S(t)f)^2|^2=(2\pi L)^{-2}\,4\pi^2L^3\sum_{(m,\ell)}|c_{m,\ell}|^2=L\sum_{(m,\ell)}|c_{m,\ell}|^2 .
```
*Counting.* For fixed $`(m,\ell)`$, a pair with $`n_1+n_2=m`$, $`n_1^2+n_2^2=\ell`$ satisfies
$`2n_1^2-2mn_1+m^2-\ell=0`$, so there are at most two such pairs. By Cauchy–Schwarz,
$`|c_{m,\ell}|^2\le2\sum_{(n_1,n_2)\to(m,\ell)}|a_{n_1}|^2|a_{n_2}|^2`$. Every pair
$`(n_1,n_2)\in S^2`$ belongs to exactly one $`(m,\ell)`$, so
$`\sum_{(m,\ell)}|c_{m,\ell}|^2\le2\sum_{n_1,n_2}|a_{n_1}|^2|a_{n_2}|^2=2\|f\|_2^4`$. $`\square`$

**Lemma 3.2 ($`L^8_tL^\infty_x`$ block estimate).** Let $`\ell\gt 0`$, let $`I\subseteq\mathbb R`$ be an interval of
length $`\le\ell`$, let $`M\ge1`$ and let $`f`$ have Fourier support in a finite set
$`S\subseteq\{|n|\lt M\}`$. Then $`t\mapsto\|S(t)f\|_\infty`$ is continuous and
```math
\Big(\int_I\|S(t)f\|_\infty^8\,\mathrm dt\Big)^{1/8}\le C_B(\ell)^{1/8}\,M^{3/8}\,\|f\|_2,\qquad
C_B(\ell):=\frac{2L(4L+1)(2L+1)^2}{(2\pi L)^3}\Big(\frac{\ell}{2\pi L^2}+1\Big).
```

*Proof.* Continuity: $`S(t)f`$ is jointly continuous and periodic in $`x`$ (Lemma 2.2(c)). For
each $`t`$, $`S(t)f`$ has Fourier support in $`S`$ and $`\|S(t)f\|_2=\|f\|_2`$. Lemma 2.4 (first and
second bounds, $`\sharp S\le2ML+1`$) gives
```math
\|S(t)f\|_\infty^8=\|S(t)f\|_\infty^4\cdot\|S(t)f\|_\infty^4
\le\frac{(4ML+1)(2ML+1)^2}{(2\pi L)^3}\,\|f\|_2^4\,\|S(t)f\|_4^4
\le M^3\frac{(4L+1)(2L+1)^2}{(2\pi L)^3}\,\|f\|_2^4\,\|S(t)f\|_4^4 .
```
The function $`t\mapsto\|S(t)f\|_4^4`$ is $`2\pi L^2`$-periodic (Lemma 2.2(d)); $`I`$ is covered by at
most $`\ell/(2\pi L^2)+1`$ consecutive periods, so Lemma 3.1 gives
$`\int_I\|S(t)f\|_4^4\,\mathrm dt\le(\ell/(2\pi L^2)+1)\,2L\|f\|_2^4`$. Combine. $`\square`$

**Lemma 3.3 ($`L^8_tL^\infty_x`$ from $`H^\sigma`$).** Let $`\ell\gt 0`$ and $`I`$ an interval of length $`\le\ell`$.
For every $`f`$ with finite Fourier support,
```math
\Big(\int_I\|S(t)f\|_\infty^8\,\mathrm dt\Big)^{1/8}\le C_S(\ell)\|f\|_{H^\sigma},\qquad
C_S(\ell):=C_B(\ell)^{1/8}\Big(1+2^\sigma\sum_{k\ge1}2^{(3/8-\sigma)k}\Big)\lt \infty .
```

*Proof.* $`f=\sum_k\Delta_kf`$ (finite sum) and $`S(t)\Delta_kf=\Delta_kS(t)f`$. By Minkowski's
inequality in $`L^8(I)`$ applied to $`t\mapsto\|S(t)\Delta_kf\|_\infty`$ and the pointwise triangle
inequality, it suffices to bound each block. Block $`k=0`$: Lemma 3.2 with $`M=1`$ and
$`\|\Delta_0f\|_2\le\|f\|_{H^\sigma}`$. Block $`k\ge1`$: Lemma 3.2 with $`M=2^k`$, and
$`\|\Delta_kf\|_2\le2^{-(k-1)\sigma}\|\Delta_kf\|_{H^\sigma}\le2^{\sigma-k\sigma}\|f\|_{H^\sigma}`$ since
$`\langle n\rangle\ge|n|\ge2^{k-1}`$ on $`B_k`$. The geometric series converges because $`\sigma\gt 3/8`$. $`\square`$

> **Remark.** Lemma 2.4's second bound ("Bernstein $`L^4\to L^\infty`$ by
> squaring") is the only place where one would normally use a reproducing kernel
> (de la Vallée-Poussin) or Littlewood–Paley theory; squaring reduces it to the trivial
> $`L^2\to L^\infty`$ bound. With it, Lemmas 3.1–3.3 use nothing but Parseval in $`(t,x)`$,
> counting and Cauchy–Schwarz. The time-interval length only enters through the number of
> periods $`2\pi L^2`$ of $`S(t)`$.

### 3.2 The space $`Y(I)`$

Throughout, $`I`$ denotes a nonempty compact interval $`[a,b]`$, $`a\le b`$. Degenerate intervals
($`a=b`$) are allowed: they occur as initial intervals (the interval $`[0,0]`$ in Proposition 8.1),
in Definition 5.1, and as one-point intersections in gluing arguments (Lemmas 3.4(c), 5.5).

**Definition 3.4.** $`Y(I)`$ is the set of $`u\in C(I;H^\sigma)`$ for which there is
$`\tilde u\in L^8(I;C(\mathbb T_L))`$ (Bochner, with respect to Lebesgue measure on $`I`$) such that
$`\tilde u(t)=u(t)`$ in $`L^2(\mathbb T_L)`$ for a.e. $`t\in I`$. Such $`\tilde u`$ is unique as an
element of $`L^8(I;C(\mathbb T_L))`$ (two of them agree a.e. in $`x`$ for a.e. $`t`$, hence everywhere
in $`x`$ for a.e. $`t`$, being continuous); we call it *the $`C`$-representative* of $`u`$. Norm:
```math
\|u\|_{Y(I)}:=\sup_{t\in I}\|u(t)\|_{H^\sigma}+\|\tilde u\|_{L^8(I;C(\mathbb T_L))} .
```
If $`u\in C(I;C(\mathbb T_L))\cap C(I;H^\sigma)`$ (e.g. $`u`$ continuous into $`E_N`$), then $`u\in Y(I)`$
with $`\tilde u=u`$.

*Singletons.* If $`I=\{a\}`$, Lebesgue measure on $`I`$ is zero, so $`L^8(I;C(\mathbb T_L))=\{0\}`$
consists of the zero equivalence class, the compatibility condition is vacuous, $`\tilde u=0`$ in
$`L^8`$, and $`\|u\|_{Y(\{a\})}=\|u(a)\|_{H^\sigma}`$; thus $`Y(\{a\})=C(\{a\};H^\sigma)\cong H^\sigma`$.
Integrals over a singleton vanish and $`|I|^\theta=0`$, so every statement below holds for
singletons with this convention.

**Lemma 3.4.** (a) $`Y(I)`$ is a Banach space. (b) For a nonempty compact subinterval
$`I'\subseteq I`$, restriction $`Y(I)\to Y(I')`$ has norm $`\le1`$. (c) If $`I=I_1\cup I_2`$ with
$`I_1,I_2`$ nonempty compact intervals that intersect, $`u\in C(I;H^\sigma)`$ and
$`u|_{I_j}\in Y(I_j)`$, then $`u\in Y(I)`$ and $`\|u\|_{Y(I)}\le\|u\|_{Y(I_1)}+\|u\|_{Y(I_2)}`$.
(d) (*Compatibility-subspace description.*) Let $`\iota_1:C(I;H^\sigma)\to L^8(I;L^2)`$ and
$`\iota_2:L^8(I;C(\mathbb T_L))\to L^8(I;L^2)`$ be induced by the continuous inclusions
$`H^\sigma\hookrightarrow L^2`$ and $`C(\mathbb T_L)\hookrightarrow L^2`$ (norms $`\le1`$ and
$`\le(2\pi L)^{1/2}`$); both are bounded linear maps. Then $`u\mapsto(u,\tilde u)`$ is an isometric
isomorphism from $`Y(I)`$ onto the closed subspace
```math
\{(u,w)\in C(I;H^\sigma)\times L^8(I;C(\mathbb T_L)):\ \iota_1u=\iota_2w\}
```
of the product, normed by $`\sup_I\|u\|_{H^\sigma}+\|w\|_{L^8(I;C(\mathbb T_L))}`$.

*Proof.* (a) Let $`(u_k)`$ be Cauchy. Then $`u_k\to u`$ in $`C(I;H^\sigma)`$ and $`\tilde u_k\to w`$ in
$`L^8(I;C(\mathbb T_L))`$ (both complete). By SF2 a subsequence satisfies $`\tilde u_{k_j}(t)\to w(t)`$
uniformly for a.e. $`t`$, while $`u_{k_j}(t)\to u(t)`$ in $`L^2`$ for all $`t`$; hence $`w(t)=u(t)`$ in
$`L^2`$ for a.e. $`t`$, i.e. $`u\in Y(I)`$ with $`\tilde u=w`$, and $`u_k\to u`$ in $`Y(I)`$. (Alternatively,
(a) follows from (d).) (b) Clear. (c) If one of $`I_1,I_2`$ is a singleton, it is contained in the
other and there is nothing to prove. Otherwise put $`\tilde u:=\tilde u_1`$ on $`I_1`$ and $`\tilde u_2`$
on $`I_2\setminus I_1`$. (d) $`u\in C(I;H^\sigma)`$ is continuous into $`L^2`$ and bounded on the compact
$`I`$, so $`\iota_1u\in L^8(I;L^2)`$ with norm $`\le|I|^{1/8}\sup_I\|u\|_{H^\sigma}`$. Equality
$`\iota_1u=\iota_2w`$ in $`L^8(I;L^2)`$ means $`u(t)=w(t)`$ in $`L^2`$ for a.e. $`t`$, which is the
condition of Definition 3.4; the second component is then determined by $`u`$ (uniqueness of the
$`C`$-representative). The subspace is the kernel of the bounded map $`(u,w)\mapsto\iota_1u-\iota_2w`$,
hence closed. $`\square`$

**Lemma 3.5 (free evolution in $`Y`$).** Let $`|I|\le2`$, $`t_0\in\mathbb R`$, $`\psi\in H^\sigma`$. Then
$`t\mapsto S(t-t_0)\psi`$ lies in $`Y(I)`$ and
```math
\|S(\cdot-t_0)\psi\|_{Y(I)}\le C_1\|\psi\|_{H^\sigma},\qquad C_1:=1+C_S(2).
```
If $`\psi\in E_N`$, its $`C`$-representative is $`t\mapsto S(t-t_0)\psi`$ itself.

*Proof.* For dyadic $`M`$, $`w_M(t):=S(t-t_0)P_M\psi`$ is continuous into $`E_M`$ (Lemma 2.2(c)),
hence $`w_M\in Y(I)`$ with $`\tilde w_M=w_M`$; by Lemma 2.2(a) and Lemma 3.3 applied on the interval
$`I-t_0`$ of length $`\le2`$, $`\|w_M-w_{M'}\|_{Y(I)}\le C_1\|P_M\psi-P_{M'}\psi\|_{H^\sigma}`$. So
$`(w_M)`$ is Cauchy in $`Y(I)`$; its limit (Lemma 3.4(a)) equals $`S(\cdot-t_0)\psi`$ in
$`C(I;H^\sigma)`$, and the bound passes to the limit. $`\square`$

**Lemma 3.6 (Duhamel operator).** Let $`|I|\le2`$, $`t_0\in I`$, $`G\in L^1(I;H^\sigma)`$ (Bochner). Define
```math
(\mathcal D_{t_0}G)(t):=-i\int_{t_0}^tS(t-s)G(s)\,\mathrm ds\qquad(t\in I),
```
an $`H^\sigma`$-valued Bochner integral (oriented: $`\int_{t_0}^t=-\int_t^{t_0}`$ for $`t\lt t_0`$). Then
$`\mathcal D_{t_0}G\in Y(I)`$, $`\mathcal D_{t_0}`$ is linear and
```math
\|\mathcal D_{t_0}G\|_{Y(I)}\le C_1\|G\|_{L^1(I;H^\sigma)} .
```

*Proof.* (i) *Continuity into $`H^\sigma`$.* $`s\mapsto S(-s)G(s)`$ is strongly measurable (it is the
a.e. limit of $`S(-s)G_m(s)`$ for simple $`G_m\to G`$ a.e., and for simple $`G_m`$ it is a finite sum
of indicator functions times continuous functions) with norm $`\|G(s)\|_{H^\sigma}`$. Hence
$`\mathcal D_{t_0}G(t)=-iS(t)\int_{t_0}^tS(-s)G(s)\,\mathrm ds`$ is continuous in $`t`$ (SF2 and
Lemma 2.2(a)) and $`\sup_t\|\mathcal D_{t_0}G(t)\|_{H^\sigma}\le\|G\|_{L^1(I;H^\sigma)}`$.

(ii) *Simple $`G`$ with values in $`E_{N_0}`$.* Let $`G=\sum_{j=1}^m\mathbf 1_{A_j}g_j`$ with $`A_j\subseteq I`$
measurable and $`g_j\in E_{N_0}`$. Then $`\mathcal D_{t_0}G`$ is continuous from $`I`$ into the
finite-dimensional space $`E_{N_0}`$, so it is its own $`C`$-representative, and (SF2 in $`E_{N_0}`$ with
the sup norm)
```math
\|\mathcal D_{t_0}G(t)\|_\infty\le\int_Ik(t,s)\,\mathrm ds,\qquad
k(t,s):=\mathbf 1_{[t_0\wedge t,\;t_0\vee t]}(s)\,\|S(t-s)G(s)\|_\infty .
```
$`k\ge0`$ is measurable on $`I\times I`$, since $`(t,s)\mapsto\|S(t-s)g_j\|_\infty`$ is continuous. By SF3
and Lemma 3.3 (for fixed $`s`$, $`t\mapsto S(t-s)G(s)`$ on $`I`$ is the free evolution of the
trigonometric polynomial $`G(s)`$ on the interval $`I-s`$ of length $`\le2`$),
```math
\|\mathcal D_{t_0}G\|_{L^8(I;C(\mathbb T_L))}\le\int_I\Big(\int_Ik(t,s)^8\,\mathrm dt\Big)^{1/8}\mathrm ds
\le C_S(2)\int_I\|G(s)\|_{H^\sigma}\,\mathrm ds .
```
With (i), $`\|\mathcal D_{t_0}G\|_{Y(I)}\le C_1\|G\|_{L^1(I;H^\sigma)}`$.

(iii) *General $`G`$.* Pick simple $`G_m`$ with values in $`\bigcup_NE_N`$ (dense in $`H^\sigma`$) and
$`G_m\to G`$ in $`L^1(I;H^\sigma)`$ (SF2). By linearity and (ii), $`(\mathcal D_{t_0}G_m)`$ is Cauchy in
$`Y(I)`$; by (i) it converges to $`\mathcal D_{t_0}G`$ in $`C(I;H^\sigma)`$; by Lemma 3.4(a)
$`\mathcal D_{t_0}G\in Y(I)`$ and the bound passes to the limit. $`\square`$

> **Remark.** The choice of the Bochner space $`L^8(I;C(\mathbb T_L))`$ (rather
> than "$`t\mapsto\|u(t)\|_{L^\infty}`$ measurable and in $`L^8`$") reduces the measurability of the
> nonlinearity to that of finitely many Fourier coefficients at a time (Lemma 4.4(a)) and makes
> $`Y(I)`$ obviously complete (Lemma 3.4(d)). Every estimate
> is proved first for finitely many modes and then extended by density, so no Minkowski
> inequality for vector-valued integrands is needed.

---

## 4. Nonlinear estimates in physical space

Identify $`\mathbb C\cong\mathbb R^2`$; $`DF`$ and $`D^2F`$ denote real derivatives, with operator norms.

**Lemma 4.1 (pointwise bounds).** $`F\in C^1(\mathbb R^2;\mathbb R^2)`$, $`F\in C^2(\mathbb R^2\setminus\{0\})`$, with
$`DF(0)=0`$ and, for $`z\ne0`$,
```math
DF(z)[w]=|z|^{p-1}w+(p-1)|z|^{p-3}\mathrm{Re}(\bar zw)\,z .
```
For all $`a,b,z\in\mathbb C`$:
(a) $`\|DF(z)\|\le p|z|^{p-1}`$;
(b) $`F(a)-F(b)=\int_0^1DF(b+\vartheta(a-b))[a-b]\,\mathrm d\vartheta`$ and
$`|F(a)-F(b)|\le p\max(|a|,|b|)^{p-1}|a-b|`$; also $`|F(a)|=|a|^p`$;
(c) $`\|DF(a)-DF(b)\|\le p(p-1)(|a|+|b|)^{p-2}|a-b|`$.

*Proof.* Write $`F(z)=g(|z|^2)z`$ with $`g(r)=r^{(p-1)/2}`$, smooth on $`(0,\infty)`$, so $`F`$ is smooth on
$`\mathbb R^2\setminus\{0\}`$, and the displayed formula follows from $`2g'(r)=(p-1)r^{(p-3)/2}`$. Then
$`|DF(z)w|\le|z|^{p-1}|w|+(p-1)|z|^{p-3}|z|^2|w|=p|z|^{p-1}|w|`$, which is (a) for $`z\neq0`$. At
$`0`$: $`|F(w)|=|w|^p=o(|w|)`$, so $`DF(0)=0`$, and (a) gives continuity of $`DF`$ at $`0`$; thus
$`F\in C^1`$. (b) is the fundamental theorem of calculus along the segment, with
$`|b+\vartheta(a-b)|\le\max(|a|,|b|)`$.
(c) For $`z\ne0`$, differentiating the formula for $`DF`$ in direction $`v`$:
```math
D^2F(z)[v,w]=2g'\big(\mathrm{Re}(\bar zv)w+\mathrm{Re}(\bar zw)v+\mathrm{Re}(\bar vw)z\big)+4g''\mathrm{Re}(\bar zv)\mathrm{Re}(\bar zw)z,
```
$`g',g''`$ evaluated at $`|z|^2`$, with $`4g''(r)=(p-1)(p-3)r^{(p-5)/2}`$. Since $`p\ge3`$,
$`\|D^2F(z)\|\le\big(3(p-1)+(p-1)(p-3)\big)|z|^{p-2}=p(p-1)|z|^{p-2}`$. If $`0\notin[a,b]`$, SF13 on the
segment gives $`\|DF(a)-DF(b)\|\le p(p-1)\max(|a|,|b|)^{p-2}|a-b|`$. If $`0\in[a,b]`$, then
$`|a-b|=|a|+|b|`$ and by (a) $`\|DF(a)-DF(b)\|\le p(|a|^{p-1}+|b|^{p-1})\le p(|a|+|b|)^{p-2}|a-b|`$. $`\square`$

**Lemma 4.2 (fractional chain rule).** Let $`f`$ be periodic, measurable, $`f\in L^\infty\cap H^\sigma`$.
Then $`F(f)\in H^\sigma`$,
```math
\|F(f)\|_2\le\|f\|_\infty^{p-1}\|f\|_2,\qquad\|F(f)\|_{H^\sigma}\le C_F\|f\|_\infty^{p-1}\|f\|_{H^\sigma},\qquad C_F:=\big(1+p^2c_2/c_1\big)^{1/2},
```
with $`c_1,c_2`$ from Lemma 2.3 for $`s=\sigma`$.

*Proof.* For every $`h`$ and a.e. $`x`$, Lemma 4.1(b) gives
$`|F(f(x+h))-F(f(x))|\le p\|f\|_\infty^{p-1}|f(x+h)-f(x)|`$, so
$`[F(f)]_\sigma\le p\|f\|_\infty^{p-1}[f]_\sigma`$; and $`|F(f)|\le\|f\|_\infty^{p-1}|f|`$. By Lemma 2.3,
$`\|F(f)\|_{H^\sigma}^2\le\|F(f)\|_2^2+c_1^{-1}[F(f)]_\sigma^2\le\|f\|_\infty^{2(p-1)}\big(\|f\|_2^2+c_1^{-1}p^2c_2\|f\|_{H^\sigma}^2\big)`$. $`\square`$

**Lemma 4.3 (difference estimate).** Let $`f,g`$ be periodic, measurable, in $`L^\infty\cap H^\sigma`$, and
$`M:=\|f\|_\infty+\|g\|_\infty`$. Then
```math
\|F(f)-F(g)\|_{H^\sigma}\le C_F'\Big(M^{p-1}\|f-g\|_{H^\sigma}+M^{p-2}\big(\|f\|_{H^\sigma}+\|g\|_{H^\sigma}\big)\|f-g\|_\infty\Big),
```
with $`C_F':=p\big(1+(p-1)2^{p-2}(c_2/c_1)^{1/2}\big)`$.

*Proof.* Put $`d:=f-g`$, $`z_\vartheta:=g+\vartheta d`$, $`H:=F(f)-F(g)`$, $`\Delta_hk(x):=k(x+h)-k(x)`$. By
Lemma 4.1(b), $`H(x)=\int_0^1DF(z_\vartheta(x))[d(x)]\,\mathrm d\vartheta`$, hence
```math
\Delta_hH(x)=\int_0^1\Big(DF(z_\vartheta(x+h))[\Delta_hd(x)]+\big(DF(z_\vartheta(x+h))-DF(z_\vartheta(x))\big)[d(x)]\Big)\mathrm d\vartheta .
```
For a.e. $`x`$, $`|z_\vartheta|\le\max(|f|,|g|)\le M`$ at $`x`$ and $`x+h`$, and
$`\Delta_hz_\vartheta=(1-\vartheta)\Delta_hg+\vartheta\Delta_hf`$. Lemma 4.1(a),(c) give
```math
|\Delta_hH(x)|\le pM^{p-1}|\Delta_hd(x)|+p(p-1)(2M)^{p-2}\|d\|_\infty\big(|\Delta_hf(x)|+|\Delta_hg(x)|\big).
```
Taking the norm of $`L^2(\mathrm dx\,|h|^{-1-2\sigma}\mathrm dh)`$ (triangle inequality):
$`[H]_\sigma\le pM^{p-1}[d]_\sigma+p(p-1)2^{p-2}M^{p-2}\|d\|_\infty([f]_\sigma+[g]_\sigma)`$; also
$`\|H\|_2\le pM^{p-1}\|d\|_2`$. By Lemma 2.3,
$`\|H\|_{H^\sigma}\le\|H\|_2+c_1^{-1/2}[H]_\sigma`$ and $`[k]_\sigma\le c_2^{1/2}\|k\|_{H^\sigma}`$; collect terms. $`\square`$

**Lemma 4.4 (nonlinear estimates in $`Y`$).** Let $`|I|\le2`$, $`u,v\in Y(I)`$, and
$`Q\in\{\mathrm{Id}\}\cup\{P_N:N\text{ dyadic}\}`$. Fix everywhere defined, strongly measurable maps
$`\tilde u,\tilde v:I\to C(\mathbb T_L)`$ representing the $`C`$-representatives of $`u,v`$ (any two such
choices agree outside a null set). Recall that each fixed $`P_N`$ is bounded on $`C(\mathbb T_L)`$:
since $`|\widehat f(n)|\le(2\pi L)^{1/2}\|f\|_\infty`$ and $`\|e_n\|_\infty=(2\pi L)^{-1/2}`$,
$`\|P_Nf\|_\infty\le d_N\|f\|_\infty`$. No bound uniform in $`N`$ on $`C(\mathbb T_L)`$ is needed or used;
on $`H^\sigma`$, $`\|P_N\|_{H^\sigma\to H^\sigma}\le1`$.

(a) (*Measurability and the main bound.*) The set
```math
E_u:=\{s\in I:\ \tilde u(s)=u(s)\text{ in }L^2\}
```
is measurable and of full measure in $`I`$, and $`\tilde u(s)\in H^\sigma`$ for $`s\in E_u`$. The map
$`s\mapsto QF(\tilde u(s))`$ is strongly measurable into $`C(\mathbb T_L)`$ and into $`L^2`$. The map
```math
G^Q_u(s):=QF(\tilde u(s))\in H^\sigma\quad(s\in E_u),\qquad G^Q_u(s):=0\quad(s\in I\setminus E_u)
```
is strongly measurable into $`H^\sigma`$, and $`G^Q_u\in L^1(I;H^\sigma)`$ (Bochner) with
```math
\|G^Q_u\|_{L^1(I;H^\sigma)}\le C_F|I|^\theta\|u\|_{Y(I)}^p .
```
Its class in $`L^1(I;H^\sigma)`$ does not depend on the choice of $`\tilde u`$; we denote it by
$`QF(\tilde u)`$. For $`s\in E_u`$, $`G^Q_u(s)`$ and $`QF(\tilde u(s))`$ are the same element of $`L^2`$.
(b) $`\|QF(\tilde u)-QF(\tilde v)\|_{L^1(I;H^\sigma)}\le C_N|I|^\theta(\|u\|_{Y(I)}+\|v\|_{Y(I)})^{p-1}\|u-v\|_{Y(I)}`$,
with $`C_N:=\max(C_F,2C_F')`$.
(c) $`\|(1-P_N)F(\tilde u)\|_{L^1(I;H^\sigma)}\to0`$ as $`N\to\infty`$, where
$`(1-P_N)F(\tilde u):=G^{\mathrm{Id}}_u-G^{P_N}_u`$.

*Proof.* (a) *The set $`E_u`$.* $`s\mapsto u(s)`$ is continuous into $`H^\sigma`$, hence into $`L^2`$, and
$`s\mapsto\tilde u(s)`$ is strongly measurable into $`C(\mathbb T_L)`$, hence into $`L^2`$ (bounded
inclusion). So $`s\mapsto\|u(s)-\tilde u(s)\|_2`$ is measurable, $`E_u`$ is its zero set, and $`E_u`$ has
full measure by Definition 3.4. For $`s\in E_u`$ the continuous function $`\tilde u(s)`$ has
$`L^2`$-class $`u(s)\in H^\sigma`$, so Lemma 4.2 applies to $`f=\tilde u(s)`$:
$`\|F(\tilde u(s))\|_{H^\sigma}\le C_F\|\tilde u(s)\|_\infty^{p-1}\|u(s)\|_{H^\sigma}`$.

*Measurability into $`C(\mathbb T_L)`$ and $`L^2`$.* $`f\mapsto F\circ f`$ is continuous on $`C(\mathbb T_L)`$
($`F`$ is uniformly continuous on bounded sets) and $`Q`$ is bounded on $`C(\mathbb T_L)`$, so
$`s\mapsto QF(\tilde u(s))`$ is strongly measurable into $`C(\mathbb T_L)`$, hence into $`L^2`$.

*Measurability into $`H^\sigma`$, by finite Fourier projections.* Let $`q_n:=1`$ if $`Q=\mathrm{Id}`$ and
$`q_n:=\mathbf 1_{S_N}(n)`$ if $`Q=P_N`$, and $`c_n(s):=q_n\widehat{F(\tilde u(s))}(n)=\widehat{QF(\tilde u(s))}(n)`$.
Since $`f\mapsto\widehat f(n)`$ is a bounded linear functional on $`C(\mathbb T_L)`$, each $`c_n`$ is
measurable. For $`m\ge0`$,
```math
G_m(s):=\mathbf 1_{E_u}(s)\,P_{2^m}QF(\tilde u(s))=\sum_{n\in S_{2^m}}\mathbf 1_{E_u}(s)\,c_n(s)\,e_n
```
is a finite sum of measurable scalar functions times fixed elements of $`H^\sigma`$, hence strongly
measurable into $`H^\sigma`$ (SF2). For $`s\in E_u`$, $`QF(\tilde u(s))\in H^\sigma`$, so
$`\|G_m(s)-G^Q_u(s)\|_{H^\sigma}^2=\sum_{|n|\ge2^m}\langle n\rangle^{2\sigma}|c_n(s)|^2\to0`$; for $`s\notin E_u`$,
$`G_m(s)=0=G^Q_u(s)`$. Thus $`G^Q_u`$ is a pointwise limit in $`H^\sigma`$ of strongly measurable maps,
hence strongly measurable (SF2). No weak-measurability (Pettis) argument is needed.

*Bound and integrability.* For $`s\in E_u`$, $`\|Q\|_{H^\sigma\to H^\sigma}\le1`$ and Lemma 4.2 give
$`\|G^Q_u(s)\|_{H^\sigma}\le C_F\|\tilde u(s)\|_\infty^{p-1}\sup_I\|u\|_{H^\sigma}`$. The function
$`s\mapsto\|\tilde u(s)\|_\infty`$ is measurable, and Hölder in time with exponents $`\frac8{p-1}`$ and
$`\frac1\theta`$ (note $`\frac{p-1}8+\theta=1`$) gives
$`\int_I\|\tilde u(s)\|_\infty^{p-1}\mathrm ds\le|I|^\theta\|\tilde u\|_{L^8(I;C)}^{p-1}`$. So $`G^Q_u`$ is Bochner
integrable with the stated bound (SF2). If $`\tilde u'`$ is another choice, it agrees with $`\tilde u`$
outside a null set $`Z`$; then the corresponding sets and maps agree outside $`Z`$.

(b) The $`C`$-representative of $`u-v`$ is $`\tilde u-\tilde v`$. On the full-measure set $`E_u\cap E_v`$,
$`G^Q_u(s)-G^Q_v(s)=Q\big(F(\tilde u(s))-F(\tilde v(s))\big)`$, and Lemma 4.3 (with $`f=\tilde u(s)`$,
$`g=\tilde v(s)`$) and $`\|Q\|_{H^\sigma\to H^\sigma}\le1`$ bound its $`H^\sigma`$-norm, with
$`M(s):=\|\tilde u(s)\|_\infty+\|\tilde v(s)\|_\infty`$, by
$`C_F'\big(M^{p-1}\|u(s)-v(s)\|_{H^\sigma}+M^{p-2}(\|u(s)\|_{H^\sigma}+\|v(s)\|_{H^\sigma})\|\tilde u(s)-\tilde v(s)\|_\infty\big)`$.
Integrate; use Hölder with exponents $`\frac8{p-1},\frac1\theta`$ for the first term and
$`\frac8{p-2},8,\frac1\theta`$ for the second ($`\frac{p-2}8+\frac18+\theta=1`$), and
$`\|M\|_{L^8(I)}\le\|u\|_{Y(I)}+\|v\|_{Y(I)}`$.
(c) For $`s\in E_u`$, $`F(\tilde u(s))\in H^\sigma`$, so $`\|(1-P_N)F(\tilde u(s))\|_{H^\sigma}\to0`$; it is
dominated by $`\|G^{\mathrm{Id}}_u(s)\|_{H^\sigma}`$, which is integrable by (a). Dominated convergence. $`\square`$

> **Remark: the range of $`p`$.** Everywhere except Proposition 10.1 (Sections 3–9,
> Lemma 10.2, Proposition 10.3, Sections 11–12) only two properties of $`p`$ are used: $`p\ge3`$ (for
> Lemma 4.1(c) with this constant; $`p\ge2`$ suffices with another constant) and $`p\lt 9`$ (so that
> $`\theta=1-\frac{p-1}8\gt 0`$). The upper bound $`p\le5`$ is used in exactly one place: Proposition
> 10.1, Step 2, where $`|t-s|^\theta\le|t-s|^{1/2}`$ for $`0\lt |t-s|\le1`$ requires $`\theta\ge\frac12`$,
> i.e. $`p\le5`$. The ranges $`\theta\in[\frac12,\frac34]`$ (§1.1) and $`\gamma\in[\frac83,8]`$ (§5) also
> assume $`p\le5`$, but they are only descriptive. In particular, the argument does not work
> verbatim for $`5\lt p\lt 9`$.
>
> *Scope.* Theorem P is claimed and proved only for $`3\le p\le5`$, the range of Theorem 1.1.
> *Possible extension (not claimed, not checked
> in detail).* For $`5\lt p\lt 9`$ one would keep the factor $`|t-s|^\theta`$ in Step 2, using
> $`|t-s|^\theta\Lambda_T^{(p-1)/8}\le|t-s|^\theta(1+\Lambda_T)`$, and replace the time mesh $`2^{-8k}`$ of
> Step 3 by $`2^{-ak}`$ with $`a\gt \max\{3,1/\theta\}`$. The time
> interpolation errors are then $`O(2^{-k/2})`$, the grids have $`O(2^{(a+4)k})`$ points, and
> $`\sum_k2^{(a+4)k}e^{-2^{k/2}/C_*}\lt \infty`$, so Steps 3–4 would go through with new constants.

---

## 5. Local theory, uniqueness in $`Y`$, stability, Galerkin convergence

In this section all intervals are closed and nonempty (compact, possibly a singleton, half-lines
or $`\mathbb R`$). $`Q`$ denotes either $`\mathrm{Id}`$ or $`P_N`$ for a dyadic $`N`$.

**Definition 5.1 (strong solutions).** Let $`J`$ be an interval, $`t_0\in J`$, $`\psi\in H^\sigma`$. A map
$`u:J\to H^\sigma`$ is a *$`Q`$-strong solution on $`J`$ with* $`u(t_0)=\psi`$ if $`u|_I\in Y(I)`$ for every
nonempty compact interval $`I\subseteq J`$ (singletons included, Definition 3.4) and, for all $`t\in J`$,
```math
u(t)=S(t-t_0)\psi-i\int_{t_0}^tS(t-s)\,QF(\tilde u(s))\,\mathrm ds, \tag{D}
```
where $`\tilde u`$ is the $`C`$-representative (the representatives on different compact $`I`$ agree
a.e. on overlaps, so $`\tilde u`$ is defined a.e. on $`J`$; the integral exists by Lemma 4.4(a) applied
on pieces of length $`\le2`$). For $`Q=\mathrm{Id}`$ we say *strong solution*, for $`Q=P_N`$
*$`N`$-truncated strong solution*. On a singleton $`J=\{t_0\}`$, a $`Q`$-strong solution is just the
value $`u(t_0)=\psi`$.

**Constants.** $`\gamma:=(p-1)/\theta\in[\frac83,8]`$ (this range uses $`3\le p\le5`$; only $`\gamma\gt 0`$
is used), $`c_0:=\tfrac12\big(2C_1C_N(4C_1)^{p-1}\big)^{-1/\theta}`$
and, for $`K\ge1`$,
```math
\delta(K):=\min\{1,\;c_0K^{-\gamma}\}.
```
Then, for every interval $`I`$ with $`|I|\le2\delta(K)`$,
```math
C_1C_N|I|^\theta(4C_1K)^{p-1}\le\tfrac12. \tag{⋆}
```
($`c_0`$, hence $`\delta`$, depends only on $`(p,L,\sigma)`$ and $`K`$.)

**Proposition 5.2 (local existence by Picard iteration).** Let $`K\ge1`$, $`t_0\in\mathbb R`$,
$`\psi\in H^\sigma`$ with $`\|\psi\|_{H^\sigma}\le K`$, and $`I`$ a compact interval with
$`t_0\in I\subseteq[t_0-\delta(K),t_0+\delta(K)]`$. Set
$`\Gamma(u)(t):=S(t-t_0)\psi+\mathcal D_{t_0}[QF(\tilde u)](t)`$. Then $`\Gamma`$ has a unique fixed point
in $`\mathcal B:=\{u\in Y(I):\|u\|_{Y(I)}\le2C_1K\}`$; it is a $`Q`$-strong solution on $`I`$ with
$`u(t_0)=\psi`$. If $`Q=P_N`$ and $`\psi\in E_N`$, the fixed point takes values in $`E_N`$, belongs to
$`C^1(I;E_N)`$, and solves the ODE $`\partial_tu=i\partial_x^2u-iP_NF(u)`$.

*Proof.* $`|I|\le2`$. For $`u\in\mathcal B`$, by Lemmas 3.5, 3.6, 4.4(a) and ($`\star`$),
```math
\|\Gamma(u)\|_{Y(I)}\le C_1K+C_1C_F|I|^\theta(2C_1K)^p\le C_1K+\big(C_1C_N|I|^\theta(4C_1K)^{p-1}\big)2C_1K\le2C_1K,
```
and for $`u,v\in\mathcal B`$, by Lemmas 3.6, 4.4(b) and ($`\star`$),
$`\|\Gamma(u)-\Gamma(v)\|_{Y(I)}\le C_1C_N|I|^\theta(4C_1K)^{p-1}\|u-v\|_{Y(I)}\le\frac12\|u-v\|_{Y(I)}`$.
$`\mathcal B`$ is closed in the Banach space $`Y(I)`$ (Lemma 3.4); apply Banach's fixed point theorem.
Truncated case: $`S(t)`$ preserves $`E_N`$ and $`P_N`$ maps into $`E_N`$, so $`\Gamma(u)`$ is $`E_N`$-valued and
the fixed point $`u`$ is continuous into $`E_N`$ (all norms on $`E_N`$ are equivalent). Then $`\tilde u=u`$,
$`s\mapsto P_NF(u(s))`$ is continuous into $`E_N`$, and (D) is the variation-of-constants formula for
the linear map $`i\partial_x^2`$ on $`E_N`$ (with $`S(t)=e^{it\partial_x^2}|_{E_N}`$); differentiate. $`\square`$

**Lemma 5.3 (re-centering).** If $`u`$ is a $`Q`$-strong solution on $`J`$ with $`u(t_0)=\psi`$, then for
every $`t_1\in J`$ it is a $`Q`$-strong solution on $`J`$ with initial time $`t_1`$ and datum $`u(t_1)`$; the
same holds for its restriction to any subinterval $`J'\ni t_1`$.

*Proof.* Apply the bounded operator $`S(t-t_1)`$ to (D) at time $`t_1`$ (it commutes with the Bochner
integral, and $`S(t-t_1)S(t_1-s)=S(t-s)`$), subtract from (D) at time $`t`$, and use additivity of
oriented integrals: $`u(t)-S(t-t_1)u(t_1)=-i\int_{t_1}^tS(t-s)QF(\tilde u(s))\,\mathrm ds`$. $`\square`$

**Lemma 5.4 (unconditional uniqueness in $`Y`$).** Let $`u,w`$ be $`Q`$-strong solutions on $`J`$ (same $`Q`$)
with $`u(t_1)=w(t_1)`$ for some $`t_1\in J`$. Then $`u=w`$ on $`J`$. Consequently, in the situation of
Proposition 5.2 every $`Q`$-strong solution $`u`$ on $`I`$ with $`u(t_0)=\psi`$ is the fixed point, and
$`\|u\|_{Y(I)}\le2C_1K`$.

*Proof.* $`\Sigma:=\{t\in J:u(t)=w(t)\}`$ is nonempty and closed in $`J`$ ($`u,w`$ are continuous into
$`H^\sigma`$). Let $`t_*\in\Sigma`$; by Lemma 5.3 both solve (D) from $`(t_*,u(t_*))`$. Let $`I_0\subseteq J`$ be
a compact interval of length $`\le2`$ that is a neighbourhood of $`t_*`$ in $`J`$, and
$`R_0:=\|u\|_{Y(I_0)}+\|w\|_{Y(I_0)}`$. For $`\eta\gt 0`$ let $`I_\eta:=I_0\cap[t_*-\eta,t_*+\eta]`$. On $`I_\eta`$,
$`u-w=\mathcal D_{t_*}[QF(\tilde u)-QF(\tilde w)]`$, so Lemmas 3.6, 4.4(b), 3.4(b) give
$`\|u-w\|_{Y(I_\eta)}\le C_1C_N(2\eta)^\theta R_0^{p-1}\|u-w\|_{Y(I_\eta)}`$. For $`\eta`$ so small that
$`C_1C_N(2\eta)^\theta R_0^{p-1}\lt 1`$ we get $`u=w`$ on $`I_\eta`$, a neighbourhood of $`t_*`$ in $`J`$. So $`\Sigma`$ is
open and closed in the connected set $`J`$. $`\square`$

**Lemma 5.5 (gluing).** Let $`J_1,J_2`$ be intervals with $`J_1\cap J_2\neq\emptyset`$, $`u_1`$ a $`Q`$-strong
solution on $`J_1`$ with $`u_1(t_0)=\psi`$, and $`u_2`$ a $`Q`$-strong solution on $`J_2`$ with
$`u_2(t_1)=u_1(t_1)`$ for some $`t_1\in J_1\cap J_2`$. Then $`u_1=u_2`$ on $`J_1\cap J_2`$, and the function
$`u`$ equal to $`u_i`$ on $`J_i`$ is a $`Q`$-strong solution on $`J_1\cup J_2`$ with $`u(t_0)=\psi`$.

*Proof.* On the interval $`J_1\cap J_2`$, both are $`Q`$-strong solutions from $`(t_1,u_1(t_1))`$
(Lemma 5.3), so they agree (Lemma 5.4). $`u`$ is continuous into $`H^\sigma`$; for compact
$`I\subseteq J_1\cup J_2`$, the sets $`I\cap J_i`$ are compact intervals whose union is $`I`$. If one of
them is empty, $`I`$ lies in the other $`J_i`$ and $`u|_I=u_i|_I\in Y(I)`$; empty intersections are
simply omitted. If both are nonempty they intersect (possibly in one point, which the singleton
convention of Definition 3.4 allows), and Lemma 3.4(c) gives $`u|_I\in Y(I)`$. For $`t\in J_2`$, insert (D)
for $`u_1(t_1)`$ (from $`t_0`$) into (D) for $`u_2(t)`$ (from $`t_1`$), as in Lemma 5.3. $`\square`$

**Lemma 5.6 (coefficient equation).** Let $`u`$ be a $`Q`$-strong solution on $`J`$ and
$`\widehat G(r,n):=\widehat{QF(\tilde u(r))}(n)`$. Then for every $`n\in\mathbb Z_L`$, $`t\mapsto\widehat{u(t)}(n)`$
is continuous, $`\widehat G(\cdot,n)\in L^1_{\rm loc}(J)`$ with
$`|\widehat G(r,n)|\le\|F(\tilde u(r))\|_2\le\|\tilde u(r)\|_\infty^{p-1}\|u(r)\|_2`$ for a.e. $`r`$, and for all
$`s,t\in J`$
```math
\widehat{u(t)}(n)-\widehat{u(s)}(n)=\int_s^t\big(-in^2\,\widehat{u(r)}(n)-i\,\widehat G(r,n)\big)\,\mathrm dr .
```

*Proof.* $`f\mapsto\widehat f(n)`$ is a bounded functional on $`L^2\supseteq H^\sigma`$; it commutes with
Bochner integrals and $`\widehat{S(\tau)f}(n)=e^{-i\tau n^2}\widehat f(n)`$. Applied to (D),
$`\widehat{u(t)}(n)=e^{-itn^2}\big(e^{it_0n^2}\widehat\psi(n)-i\int_{t_0}^te^{irn^2}\widehat G(r,n)\,\mathrm dr\big)`$, a
product of a smooth and an absolutely continuous function whose a.e. derivative is
$`-in^2\widehat{u(t)}(n)-i\widehat G(t,n)`$. The bound on $`\widehat G`$ is Bessel's inequality plus Lemma 4.2. $`\square`$

**Lemma 5.7 (stability: full versus truncated).** Let $`K\ge1`$, $`t_0\in\mathbb R`$, and $`I`$ compact with
$`t_0\in I\subseteq[t_0-\delta(K),t_0+\delta(K)]`$. Let $`u`$ be a strong solution on $`I`$ and $`v`$ an
$`N`$-truncated strong solution on $`I`$, with $`\|u(t_0)\|_{H^\sigma}\le K`$ and $`\|v(t_0)\|_{H^\sigma}\le K`$.
Then $`\|u\|_{Y(I)},\|v\|_{Y(I)}\le2C_1K`$ and
```math
\|u-v\|_{Y(I)}\le2C_1\Big(\|u(t_0)-v(t_0)\|_{H^\sigma}+\|(1-P_N)F(\tilde u)\|_{L^1(I;H^\sigma)}\Big).
```

*Proof.* The bounds are Lemma 5.4. By Lemma 5.3 both solve (D) from $`t_0`$, so
```math
u-v=S(\cdot-t_0)\big(u(t_0)-v(t_0)\big)+\mathcal D_{t_0}\big[(1-P_N)F(\tilde u)\big]+\mathcal D_{t_0}\big[P_NF(\tilde u)-P_NF(\tilde v)\big].
```
Lemmas 3.5, 3.6, 4.4(b) and ($`\star`$) bound the $`Y(I)`$-norm of the last term by
$`\frac12\|u-v\|_{Y(I)}`$; absorb it. $`\square`$

**Lemma 5.8 (deterministic convergence of Galerkin solutions).** Let $`T\gt 0`$ and let $`u`$ be a strong
solution on $`[-T,T]`$ with $`u(0)=\varphi\in H^\sigma`$. For dyadic $`N`$ let
$`v_N(t):=\Psi^N_t(P_N\varphi)`$ be the global solution of the truncated ODE (Lemma 6.1 below, which
does not depend on this section). Then $`v_N`$ is an $`N`$-truncated strong solution on $`\mathbb R`$, and
```math
\sup_{|t|\le T}\|v_N(t)-u(t)\|_{H^\sigma}+\|v_N-u\|_{Y([-T,T])}\longrightarrow0\qquad(N\to\infty).
```

*Proof.* $`v_N\in C^1(\mathbb R;E_N)`$ satisfies (D) with $`Q=P_N`$ by variation of constants, and is
continuous into $`C(\mathbb T_L)`$, so it is in $`Y(I)`$ for every compact $`I`$ with $`\tilde v_N=v_N`$.
Let $`K:=1+\sup_{|t|\le T}\|u(t)\|_{H^\sigma}`$, $`\delta:=\delta(K)`$, $`J:=\lceil T/\delta\rceil`$ and
$`t_j:=\mathrm{sign}(j)\min(|j|\delta,T)`$ for $`|j|\le J`$. We show by induction on $`j=0,1,\dots,J`$
(and likewise for $`j=0,-1,\dots,-J`$) that $`\|v_N(t_j)-u(t_j)\|_{H^\sigma}\to0`$. For $`j=0`$ this is
$`\|P_N\varphi-\varphi\|_{H^\sigma}\to0`$. If it holds for $`j\lt J`$, then $`\|v_N(t_j)\|_{H^\sigma}\le K`$ for $`N`$ large,
and Lemma 5.7 on $`I:=[t_j,t_{j+1}]\subseteq[t_j-\delta,t_j+\delta]`$ gives
$`\|u-v_N\|_{Y(I)}\le2C_1(\|u(t_j)-v_N(t_j)\|_{H^\sigma}+\|(1-P_N)F(\tilde u)\|_{L^1(I;H^\sigma)})\to0`$ by the
induction hypothesis and Lemma 4.4(c). The finitely many intervals $`[t_j,t_{j+1}]`$ cover
$`[-T,T]`$; use Lemma 3.4(c). $`\square`$

> **Remark.** Bourgain's quantitative approximation uses a second regularity
> $`\sigma'\gt \sigma`$ to make $`\|(1-P_N)F(u_N)\|_{H^\sigma}\lesssim N^{\sigma-\sigma'}`$. Here the error term
> involves the *full* solution $`u`$, which is fixed when $`N\to\infty`$, so dominated convergence
> (Lemma 4.4(c)) suffices and a single index $`\sigma`$ is used throughout. The price is that
> Lemma 5.8 has no rate, which the argument never needs.

---

## 6. The truncated dynamics

Fix a dyadic $`N`$. Coordinates on $`E_N`$: $`v=\sum_{n\in S_N}a_ne_n`$, $`a_n=\alpha_n+i\beta_n`$; this
identifies $`E_N`$ with $`\mathbb R^{2d_N}`$, and "$`\mathrm dv`$" is Lebesgue measure
$`\prod_n\mathrm d\alpha_n\mathrm d\beta_n`$. By SF1, $`\|v\|_2^2=\sum_n|a_n|^2`$ and
$`\|\partial_xv\|_2^2=\sum_nn^2|a_n|^2`$. Put
```math
H_N(v):=\tfrac12\|\partial_xv\|_2^2+V(v),\qquad M(v):=\|v\|_2^2\qquad(v\in E_N).
```

**Lemma 6.1 (truncated ODE).** (a) In coordinates, the truncated equation
$`i\partial_tv+\partial_x^2v=P_NF(v)`$ on $`E_N`$ reads
```math
\dot a_n=X_n(a):=-i\big(n^2a_n+c_n(a)\big),\qquad c_n(a):=\mathcal F_n(F(v))=\int_0^{2\pi L}F(v)\overline{e_n}\,\mathrm dx,\qquad n\in S_N,
```
and $`X\in C^1(\mathbb R^{2d_N};\mathbb R^{2d_N})`$.
(b) $`H_N\in C^2`$, and $`\dot\alpha_n=\partial H_N/\partial\beta_n`$, $`\dot\beta_n=-\partial H_N/\partial\alpha_n`$;
in particular $`\mathrm{div}X=0`$.
(c) $`H_N`$ and $`M`$ are constant along solutions.
(d) Every solution is global. The flow $`\Psi^N:\mathbb R\times E_N\to E_N`$ is continuous, each
$`\Psi^N_t`$ is a $`C^1`$-diffeomorphism with inverse $`\Psi^N_{-t}`$, $`\Psi^N_{t+s}=\Psi^N_t\circ\Psi^N_s`$, and
$`\det D\Psi^N_t\equiv1`$.

*Proof.* (a) Take the $`n`$-th coefficient of $`\partial_tv=i\partial_x^2v-iP_NF(v)`$. Since
$`z\mapsto F(z)`$ is $`C^1`$ (Lemma 4.1) and $`a\mapsto v(x)`$ is linear, differentiation under the
integral over the compact $`[0,2\pi L]`$ shows $`c_n\in C^1`$.
(b) The function $`\Phi_{p}(z):=|z|^{p+1}/(p+1)`$ has real gradient $`F(z)`$ with respect to the real
inner product $`\mathrm{Re}(\bar zw)`$ on $`\mathbb C\cong\mathbb R^2`$, and $`F\in C^1`$, so
$`\Phi_p\in C^2`$ and $`V\in C^2(E_N)`$. Differentiating under the integral in the directions
$`e_n`$ and $`ie_n`$:
```math
\frac{\partial V}{\partial\alpha_n}=\int\mathrm{Re}\big(\overline{F(v)}\,e_n\big)=\mathrm{Re}c_n,\qquad
\frac{\partial V}{\partial\beta_n}=\int\mathrm{Re}\big(\overline{F(v)}\,ie_n\big)=\mathrm{Im}c_n .
```
Hence $`\partial_{\alpha_n}H_N=n^2\alpha_n+\mathrm{Re}c_n`$, $`\partial_{\beta_n}H_N=n^2\beta_n+\mathrm{Im}c_n`$, and
$`X_n=-i(n^2a_n+c_n)=(n^2\beta_n+\mathrm{Im}c_n)-i(n^2\alpha_n+\mathrm{Re}c_n)`$, which is the claim.
$`\mathrm{div}X=\sum_n(\partial_{\alpha_n}\partial_{\beta_n}H_N-\partial_{\beta_n}\partial_{\alpha_n}H_N)=0`$ by Schwarz.
(c) $`\frac{\mathrm d}{\mathrm dt}H_N=\sum_n(\partial_{\alpha_n}H_N\,\dot\alpha_n+\partial_{\beta_n}H_N\,\dot\beta_n)=0`$.
For the mass, $`\alpha_n\dot\alpha_n+\beta_n\dot\beta_n=\mathrm{Re}(\bar a_n\dot a_n)=\mathrm{Im}(\bar a_nc_n)`$, so by
Parseval (the coefficients of $`v`$ vanish off $`S_N`$)
$`\frac{\mathrm d}{\mathrm dt}M=2\mathrm{Im}\sum_nc_n\bar a_n=2\mathrm{Im}\int_0^{2\pi L}F(v)\bar v\,\mathrm dx=2\mathrm{Im}\int|v|^{p+1}=0`$.
(d) SF4: local solutions exist and are unique; by (c) they stay on a sphere $`\{M=\mathrm{const}\}`$,
hence are global. The remaining properties are SF4; $`\partial_t\det D\Psi^N_t=(\mathrm{div}X)\det D\Psi^N_t=0`$
and $`\det D\Psi^N_0=1`$. $`\square`$

**Lemma 6.2 (Liouville; invariance of the finite-dimensional Gibbs measure).** Let
$`\rho=h(H_N,M)`$ with $`h:\mathbb R^2\to[0,\infty)`$ Borel and $`\int_{E_N}\rho\,\mathrm dv\lt \infty`$. Then for every
$`t\in\mathbb R`$ and bounded Borel $`f:E_N\to\mathbb R`$,
$`\int f(\Psi^N_t(v))\rho(v)\,\mathrm dv=\int f(v)\rho(v)\,\mathrm dv`$.
In particular, let $`\gamma_N:=(P_N)_*\mathfrak g_L`$ (a measure on $`E_N`$),
$`\mathcal Z_N:=\int_{E_N}e^{-V}\mathrm d\gamma_N=\int e^{-V(P_N\varphi)}\,\mathrm d\mathfrak g_L(\varphi)\in(0,1]`$ and
$`\nu_N:=\mathcal Z_N^{-1}e^{-V}\gamma_N`$. Then $`\nu_N\circ(\Psi^N_t)^{-1}=\nu_N`$ for all $`t\in\mathbb R`$.

*Proof.* By Lemma 6.1(c), $`\rho\circ\Psi^N_t=\rho`$. For $`f\ge0`$, SF5 with $`|\det D\Psi^N_t|=1`$ gives
$`\int f(\Psi^N_tv)\rho(v)\,\mathrm dv=\int(f\rho)(\Psi^N_tv)\,|\det D\Psi^N_t(v)|\,\mathrm dv=\int f\rho`$; split a
bounded $`f`$ into positive and negative parts. For the second claim: by (G) and SF6(d), under
$`\mathfrak g_L`$ the coefficients $`a_n=\gamma_n/\langle n\rangle`$, $`n\in S_N`$, are independent with densities
$`\frac{\langle n\rangle^2}{2\pi}e^{-\langle n\rangle^2|a_n|^2/2}`$; so $`\gamma_N`$ has Lebesgue density
$`c^\gamma_N\exp(-\tfrac12\sum_n(1+n^2)|a_n|^2)=c^\gamma_N\exp(-\tfrac12\|\partial_xv\|_2^2-\tfrac12M(v))`$ with
$`c^\gamma_N=\prod_{n\in S_N}\frac{\langle n\rangle^2}{2\pi}`$, and $`\nu_N`$ has density
$`\mathcal Z_N^{-1}c^\gamma_N\exp(-H_N(v)-\tfrac12M(v))`$, a function of $`(H_N,M)`$. $`\mathcal Z_N\gt 0`$ because
$`e^{-V}\gt 0`$. $`\square`$

> **Remark.** The Galerkin dynamics is used only on $`E_N`$ (the high modes of
> the datum are simply discarded, $`v_N(0)=P_N\varphi`$); no measure-preserving dynamics on the
> complement is needed, because Lemma 5.8 compares the low-mode solution directly with the full
> solution. The truncation is the sharp projection onto $`|n|\lt N`$, applied both in the equation and
> in the potential $`V(P_N\varphi)`$; this is what makes $`\nu_N`$ exactly invariant.

---

## 7. The measures

**Lemma 7.1 (Gaussian tails of the $`H^\sigma`$-norm).** Let
$`C_G:=\exp\big(\sum_{n\in\mathbb Z_L}\langle n\rangle^{2\sigma-2}\big)\lt \infty`$. Then
$`\int\exp(\tfrac14\mathcal N_\sigma(\varphi)^2)\,\mathrm d\mathfrak g_L\le C_G`$, and for all $`K\ge0`$ and dyadic $`N`$:
```math
\mathfrak g_L(\mathcal N_\sigma\gt K)\le C_Ge^{-K^2/4},\qquad\mathfrak g_L(\|P_N\varphi\|_{H^\sigma}\gt K)\le C_Ge^{-K^2/4},\qquad
\mu_L(\mathcal N_\sigma\gt K)\le\mathcal Z_L^{-1}C_Ge^{-K^2/4}.
```
In particular $`\mu_L`$- and $`\mathfrak g_L`$-a.e. $`\varphi`$ lies in $`C_{\rm per}`$ and has $`\mathcal N_\sigma(\varphi)\lt \infty`$,
i.e. $`\varphi|_{[0,2\pi L]}`$ defines an element of $`H^\sigma(\mathbb T_L)`$.

*Proof.* $`\mathcal N_\sigma(\varphi)^2=\sum_n\langle n\rangle^{2\sigma-2}|\gamma_n|^2`$. By independence and SF6(c) with
$`s=\frac14\langle n\rangle^{2\sigma-2}\le\frac14`$, for finite $`S`$:
$`\mathbb E\exp(\frac14\sum_{n\in S}\langle n\rangle^{2\sigma-2}|\gamma_n|^2)=\prod_{n\in S}(1-\frac12\langle n\rangle^{2\sigma-2})^{-1}\le \exp(\sum_{n\in S}\langle n\rangle^{2\sigma-2})`$, using $`-\log(1-x)\le2x`$ on $`[0,\frac12]`$. Monotone convergence
in $`S`$. The series converges since $`2-2\sigma\gt 1`$. Chebyshev's inequality; $`\|P_N\varphi\|_{H^\sigma}\le\mathcal N_\sigma(\varphi)`$;
$`\mu_L\le\mathcal Z_L^{-1}\mathfrak g_L`$. $`\square`$

**Lemma 7.2 (Gaussian block bounds).** For $`\varphi\in C(\mathbb R;\mathbb C)`$ write
$`\Delta_k\varphi:=\sum_{n\in B_k}\mathcal F_n(\varphi)e_n`$. With $`C_*:=16(L+1)/(\pi L)`$, for all $`k\ge0`$,
$`x\in\mathbb R`$, $`\lambda\gt 0`$:
```math
\mathfrak g_L(|\Delta_k\varphi(x)|\gt \lambda)\le4\exp(-\lambda^22^k/C_*),\qquad\mu_L(|\Delta_k\varphi(x)|\gt \lambda)\le4\mathcal Z_L^{-1}\exp(-\lambda^22^k/C_*).
```
Moreover, for $`\mathfrak g_L`$-a.e. (equivalently $`\mu_L`$-a.e.) $`\varphi`$: $`\sum_k\|\Delta_k\varphi\|_\infty\lt \infty`$ and
$`P_N\varphi\to\varphi`$ uniformly on $`\mathbb R`$ as $`N\to\infty`$.

*Proof.* $`\Delta_k\varphi(x)=\sum_{n\in B_k}\gamma_n\langle n\rangle^{-1}e_n(x)`$; by SF6(b) its real and imaginary
parts are $`N(0,v_k)`$ with $`v_k=(2\pi L)^{-1}\sum_{n\in B_k}\langle n\rangle^{-2}`$. For $`k\ge1`$,
$`\langle n\rangle\ge2^{k-1}`$ on $`B_k`$ and $`\sharp B_k\le2^{k+1}(L+1)`$, so $`v_k\le2^{-k}\cdot4(L+1)/(\pi L)`$; for
$`k=0`$, $`v_0\le(2L+1)/(2\pi L)`$, which obeys the same bound. By SF6(a),
$`\mathbb P(|Z|\gt \lambda)\le\mathbb P(|\mathrm{Re}Z|\gt \lambda/\sqrt2)+\mathbb P(|\mathrm{Im}Z|\gt \lambda/\sqrt2)\le4e^{-\lambda^2/(4v_k)}`$.
The $`\mu_L`$ bound follows from $`\mu_L\le\mathcal Z_L^{-1}\mathfrak g_L`$.

Summability: let $`X_k\subseteq[0,2\pi L]`$ be a grid of $`m_k:=\lceil2\pi L\,2^{3k}\rceil`$ equally spaced points
(mesh $`\le2^{-3k}`$). By Lemma 2.4 (third bound with $`M=2^k`$) and $`\|\Delta_k\varphi\|_2\le\|\varphi\|_{L^2(0,2\pi L)}`$,
```math
\|\Delta_k\varphi\|_\infty\le\max_{x\in X_k}|\Delta_k\varphi(x)|+C_L'2^{-3k/2}\|\varphi\|_{L^2(0,2\pi L)},\qquad C_L':=\big(2(L+1)/(2\pi L)\big)^{1/2}.
```
The events $`E_k:=\{\max_{X_k}|\Delta_k\varphi|\gt 2^{-k/4}\}`$ are Borel and
$`\mathfrak g_L(E_k)\le4m_ke^{-2^{k/2}/C_*}`$, which is summable; by Borel–Cantelli (SF7), a.s. only
finitely many $`E_k`$ occur, so $`\sum_k\|\Delta_k\varphi\|_\infty\lt \infty`$. Then $`P_{2^K}\varphi=\sum_{k\le K}\Delta_k\varphi`$
converges uniformly on $`\mathbb R`$ to a continuous periodic $`\psi`$; integrating termwise,
$`\mathcal F_n(\psi)=\mathcal F_n(\varphi)`$ for all $`n`$, so $`\psi=\varphi`$ for $`\varphi\in C_{\rm per}`$ (SF1). $`\square`$

**Lemma 7.3 (truncated Gibbs measures).** Define on $`C(\mathbb R;\mathbb C)`$
```math
\rho_N(\varphi):=\mathcal Z_N^{-1}e^{-V(P_N\varphi)},\qquad\mu_{L,N}:=\rho_N\,\mathfrak g_L,\qquad\rho(\varphi):=\mathcal Z_L^{-1}e^{-V(\varphi)}
```
(so $`\mu_L=\rho\,\mathfrak g_L`$). Then:
(a) the law of $`P_N\varphi`$ under $`\mu_{L,N}`$ is $`\nu_N`$;
(b) $`\mathcal Z_N\to\mathcal Z_L`$ and $`\epsilon_N:=\int|\rho_N-\rho|\,\mathrm d\mathfrak g_L\to0`$; hence
$`|\int h\,\mathrm d\mu_{L,N}-\int h\,\mathrm d\mu_L|\le\|h\|_\infty\epsilon_N`$ for every bounded Borel $`h`$ (convergence in
total variation);
(c) $`\mathcal Z_N\ge\mathcal Z_L/2`$ for all $`N\ge N_0`$, where $`N_0`$ depends only on $`(p,L)`$.

*Proof.* (a) $`\int f(P_N\varphi)\,\mathrm d\mu_{L,N}=\mathcal Z_N^{-1}\int(fe^{-V})(P_N\varphi)\,\mathrm d\mathfrak g_L=\mathcal Z_N^{-1}\int_{E_N}fe^{-V}\,\mathrm d\gamma_N=\int f\,\mathrm d\nu_N`$.
(b) By Lemma 7.2, $`P_N\varphi\to\varphi`$ uniformly on $`[0,2\pi L]`$ for $`\mathfrak g_L`$-a.e. $`\varphi`$, and $`V`$ is continuous for
uniform convergence on $`[0,2\pi L]`$; so $`e^{-V(P_N\varphi)}\to e^{-V(\varphi)}`$ a.s., with bound $`1`$. Dominated
convergence gives $`L^1(\mathfrak g_L)`$ convergence and $`\mathcal Z_N\to\mathcal Z_L\gt 0`$, and then
$`\epsilon_N\le\mathcal Z_N^{-1}\|e^{-V(P_N\cdot)}-e^{-V}\|_{L^1(\mathfrak g_L)}+|\mathcal Z_N^{-1}-\mathcal Z_L^{-1}|\mathcal Z_L\to0`$.
(c) From (b). $`\square`$

**Lemma 7.4 (stationarity of the truncated low-mode law).** For every dyadic $`N`$, $`t\in\mathbb R`$ and bounded
Borel $`h:E_N\to\mathbb R`$:
$`\int h(\Psi^N_t(P_N\varphi))\,\mathrm d\mu_{L,N}(\varphi)=\int h(P_N\varphi)\,\mathrm d\mu_{L,N}(\varphi)`$.
Equivalently, with $`T_{N,t}(\varphi):=\Psi^N_t(P_N\varphi)`$ and $`E_N`$ viewed as a space of trigonometric
polynomials (so $`E_N\subseteq C_{\rm per}`$),
```math
(T_{N,t})_*\mu_{L,N}=(P_N)_*\mu_{L,N}=\nu_N\qquad\text{as measures on }E_N .
```
The map $`T_{N,t}`$ is continuous from $`C(\mathbb R;\mathbb C)`$ to $`E_N`$.

*Proof.* Lemma 7.3(a) and Lemma 6.2; continuity from Lemma 2.1(b) and Lemma 6.1(d). $`\square`$

*Caution.* $`\mu_{L,N}`$ itself is not invariant under $`T_{N,t}`$, not even for $`t=0`$: the pushforward
$`(T_{N,t})_*\mu_{L,N}`$ is concentrated on $`E_N`$, whereas $`\mu_{L,N}(E_N)=0`$ (its density with respect to
$`\mathfrak g_L`$ is positive, and under $`\mathfrak g_L`$ every coefficient $`\mathcal F_n`$, $`n\notin S_N`$, is a
nondegenerate Gaussian, so $`\mathfrak g_L(E_N)=0`$). Only the low-mode identity above is used
(Proposition 8.1, Proposition 9.1); no dynamics on the high modes is needed.

> **Remark.** Using only dyadic $`N`$ lets Lemma 7.3(b) rest on the a.s. uniform
> convergence of the dyadic partial sums (Lemma 7.2), which is proved by the same grid argument
> as the joint continuity in Section 10. For non-dyadic sharp truncations one would instead show
> $`V(P_N\varphi)\to V(\varphi)`$ in $`\mathfrak g_L`$-probability via Gaussian $`L^{p+1}`$-moments; this is not needed.
> No Brascamp–Lieb inequality is needed at fixed $`L`$: the comparison $`\mu_L\le\mathcal Z_L^{-1}\mathfrak g_L`$
> suffices, with constants depending on $`L`$.

---

## 8. Bourgain's globalization

For $`\varphi\in C_{\rm per}`$ with $`\mathcal N_\sigma(\varphi)\lt \infty`$ we identify $`\varphi`$ with the element of $`H^\sigma`$
having coefficients $`\mathcal F_n(\varphi)`$ (equivalently, the $`L^2`$-class of $`\varphi|_{[0,2\pi L]}`$); in particular
$`\|\varphi\|_{H^\sigma}=\mathcal N_\sigma(\varphi)`$ and $`\|P_N\varphi-\varphi\|_{H^\sigma}\to0`$.

**Proposition 8.1 (good sets).** Let $`T\ge1`$ and $`\varepsilon\in(0,1]`$. Choose $`K=K(T,\varepsilon)\ge1`$ so large that
```math
\big(2T\max\{1,c_0^{-1}K^\gamma\}+3\big)\cdot2\mathcal Z_L^{-1}C_G\,e^{-K^2/4}\le\varepsilon \tag{8.1}
```
(possible because the left side tends to $`0`$ as $`K\to\infty`$). Let $`\delta:=\delta(K)`$, $`J:=\lceil T/\delta\rceil`$,
and for dyadic $`N`$
```math
G_N:=\big\{\varphi\in C(\mathbb R;\mathbb C):\ \|\Psi^N_{j\delta}(P_N\varphi)\|_{H^\sigma}\le K\ \text{for all }j\in\mathbb Z,\ |j|\le J\big\},
```
```math
G(T,\varepsilon):=C_{\rm per}\cap\{\mathcal N_\sigma\lt \infty\}\cap\limsup_{N}G_N .
```
Then $`G(T,\varepsilon)`$ is Borel, $`\mu_L(G(T,\varepsilon))\ge1-\varepsilon`$, and for every $`\varphi\in G(T,\varepsilon)`$ there is a
strong solution $`u`$ on $`[-J\delta,J\delta]\supseteq[-T,T]`$ with $`u(0)=\varphi`$ and $`\|u(j\delta)\|_{H^\sigma}\le K`$ for
$`|j|\le J`$. ($`K`$, $`\delta`$, $`J`$ depend only on $`(p,L,\sigma,T,\varepsilon)`$.)

*Proof.* *Borel.* Each $`G_N`$ is closed, since $`\varphi\mapsto\Psi^N_{j\delta}(P_N\varphi)`$ is continuous (Lemma 7.4) and the
norm is continuous on $`E_N`$; a $`\limsup`$ of closed sets is Borel; $`C_{\rm per}`$ is closed and
$`\mathcal N_\sigma`$ is Borel (Lemma 2.1).

*Measure.* $`J\le T/\delta+1\le T\max\{1,c_0^{-1}K^\gamma\}+1`$. For $`N\ge N_0`$, by Lemma 7.4 (with
$`h=\mathbf 1_{\{\|\cdot\|_{H^\sigma}\gt K\}}`$), $`\rho_N\le\mathcal Z_N^{-1}\le2\mathcal Z_L^{-1}`$ (Lemma 7.3(c)), Lemma 7.1 and (8.1),
```math
\mu_{L,N}(G_N^c)\le\sum_{|j|\le J}\mu_{L,N}\big(\|\Psi^N_{j\delta}(P_N\varphi)\|_{H^\sigma}\gt K\big)=(2J+1)\,\mu_{L,N}\big(\|P_N\varphi\|_{H^\sigma}\gt K\big)
\le(2J+1)\,2\mathcal Z_L^{-1}C_Ge^{-K^2/4}\le\varepsilon .
```
Hence $`\mu_L(G_N)\ge1-\varepsilon-\epsilon_N`$ (Lemma 7.3(b)), and by SF7
$`\mu_L(\limsup_NG_N)\ge\limsup_N\mu_L(G_N)\ge1-\varepsilon`$. Intersect with the full-measure set of Lemma 7.1.

*Existence.* Fix $`\varphi\in G(T,\varepsilon)`$; the set $`\mathcal N_\varphi:=\{N:\varphi\in G_N\}`$ is infinite. Put
$`v_N(t):=\Psi^N_t(P_N\varphi)`$, an $`N`$-truncated strong solution on $`\mathbb R`$ (proof of Lemma 5.8). We show for
$`j=0,1,\dots,J`$:

> C($`j`$): there is a strong solution $`u`$ on $`[0,j\delta]`$ with $`u(0)=\varphi`$ (for $`j=0`$ the interval is the
> singleton $`[0,0]`$, and this means $`u(0):=\varphi`$; see Definitions 3.4 and 5.1),
> $`\|u(j\delta)\|_{H^\sigma}\le K`$, and $`\|v_N(j\delta)-u(j\delta)\|_{H^\sigma}\to0`$ as $`N\to\infty`$, $`N\in\mathcal N_\varphi`$.

C(0): $`\|P_N\varphi\|_{H^\sigma}\le K`$ for $`N\in\mathcal N_\varphi`$ and $`P_N\varphi\to\varphi`$ in $`H^\sigma`$, so
$`\|\varphi\|_{H^\sigma}\le K`$. C($`j`$) $`\Rightarrow`$ C($`j+1`$): Proposition 5.2 with $`t_0=j\delta`$, $`\psi=u(j\delta)`$,
$`I=[j\delta-\delta,j\delta+\delta]`$ gives a strong solution on $`I`$ through $`u(j\delta)`$; for $`j\ge1`$ glue it to $`u`$
(Lemma 5.5), and for $`j=0`$ restrict it to $`[0,\delta]`$ (Lemma 5.3). This yields a strong solution on $`[0,(j+1)\delta]`$ with $`u(0)=\varphi`$. For $`N\in\mathcal N_\varphi`$,
$`\|v_N(j\delta)\|_{H^\sigma}\le K`$ because $`\varphi\in G_N`$, so Lemma 5.7 on $`I'=[j\delta,(j+1)\delta]`$ gives
```math
\|u((j+1)\delta)-v_N((j+1)\delta)\|_{H^\sigma}\le2C_1\Big(\|u(j\delta)-v_N(j\delta)\|_{H^\sigma}+\|(1-P_N)F(\tilde u)\|_{L^1(I';H^\sigma)}\Big)\longrightarrow0
```
along $`\mathcal N_\varphi`$, by C($`j`$) and Lemma 4.4(c). Then
$`\|u((j+1)\delta)\|_{H^\sigma}=\lim_{N\in\mathcal N_\varphi}\|v_N((j+1)\delta)\|_{H^\sigma}\le K`$. The negative direction is
identical (intervals $`[(j-1)\delta,j\delta]`$); glue the two halves at $`0`$ (Lemma 5.5). $`\square`$

**Corollary 8.2 (global strong solutions).** Let
```math
A_{\rm glob}:=\bigcap_{T\in\mathbb N}\ \bigcup_{k\in\mathbb N}G(T,2^{-k}).
```
Then $`A_{\rm glob}`$ is Borel, $`A_{\rm glob}\subseteq C_{\rm per}\cap\{\mathcal N_\sigma\lt \infty\}`$, $`\mu_L(A_{\rm glob})=1`$, and for every
$`\varphi\in A_{\rm glob}`$ there is a unique strong solution $`U(\varphi)`$ on $`\mathbb R`$ with $`U(\varphi)(0)=\varphi`$. For every
$`\varphi\in A_{\rm glob}`$ and $`T\gt 0`$,
```math
\sup_{|t|\le T}\|\Psi^N_t(P_N\varphi)-U(\varphi)(t)\|_{H^\sigma}+\|\Psi^N_\cdot(P_N\varphi)-U(\varphi)\|_{Y([-T,T])}\to0\quad(N\to\infty),
```
and for every $`(t,n)\in\mathbb R\times\mathbb Z_L`$ the map $`A_{\rm glob}\ni\varphi\mapsto\widehat{U(\varphi)(t)}(n)`$ is Borel (a pointwise limit of
the continuous maps $`\varphi\mapsto\mathcal F_n(\Psi^N_t(P_N\varphi))`$).

*Proof.* $`\mu_L(\bigcup_kG(T,2^{-k}))\ge1-2^{-k}`$ for every $`k`$, so it equals $`1`$; intersect over $`T`$. For
$`\varphi\in A_{\rm glob}`$ and $`T\in\mathbb N`$, Proposition 8.1 gives a strong solution $`u_T`$ on $`[-T,T]`$ with
$`u_T(0)=\varphi`$; by Lemma 5.4, $`u_{T+1}=u_T`$ on $`[-T,T]`$, so $`U(\varphi)(t):=u_T(t)`$ ($`|t|\le T`$) is well defined, and it
is a strong solution on $`\mathbb R`$; uniqueness is Lemma 5.4. The convergence is Lemma 5.8; continuity of the
approximating maps is Lemma 7.4. $`\square`$

This is the first of the two limits of §0.2, item 9 (coefficient measurability). The convergence
holds in $`C_tH^\sigma`$ and $`L^8_tC_x`$ only, and gives no convergence of the Galerkin flows at fixed
$`(t,x)`$; evaluations of the continuous solution are obtained separately in Lemma 12.2.

> **Remark: negative times.** The truncated flows $`\Psi^N_t`$ are defined and
> $`\nu_N`$-preserving for all $`t\in\mathbb R`$, the local theory is two-sided (intervals
> $`[t_0-\delta,t_0+\delta]`$), and the good sets control the grid $`j\delta`$, $`|j|\le J`$. So negative times are
> treated exactly like positive ones; no time-reversal or conjugation argument is needed. (Both
> symmetries hold — $`\overline{u(-t)}`$ solves the equation, $`P_N`$ commutes with conjugation because
> $`S_N=-S_N`$, and $`\mu_L`$ is conjugation invariant — and could replace the two-sided argument.)

---

## 9. Invariance of the Fourier-coefficient laws

**Proposition 9.1.** For every $`t\in\mathbb R`$, the pushforward of $`\mu_L|_{A_{\rm glob}}`$ under
$`\varphi\mapsto\big(\widehat{U(\varphi)(t)}(n)\big)_{n\in\mathbb Z_L}`$ equals $`\mathcal F_*\mu_L`$, as Borel probability measures on
$`\mathbb C^{\mathbb Z_L}`$.

*Proof.* By SF8 it suffices to fix a finite $`\Lambda\subseteq\mathbb Z_L`$ and a bounded continuous
$`f:\mathbb C^\Lambda\to\mathbb R`$ and to show
$`\int_{A_{\rm glob}}f\big((\widehat{U(\varphi)(t)}(n))_{n\in\Lambda}\big)\,\mathrm d\mu_L=\int f\big((\mathcal F_n\varphi)_{n\in\Lambda}\big)\,\mathrm d\mu_L`$.
For dyadic $`N\gt \max_{n\in\Lambda}|n|`$ let $`h_N(v):=f((\widehat v(n))_{n\in\Lambda})`$, bounded and continuous on $`E_N`$. Then:

1. $`\int h_N(\Psi^N_t(P_N\varphi))\,\mathrm d\mu_L\to`$ LHS by dominated convergence, since
   $`\Psi^N_t(P_N\varphi)\to U(\varphi)(t)`$ in $`H^\sigma`$, hence coefficientwise, for $`\varphi\in A_{\rm glob}`$ (Corollary 8.2),
   and $`\mu_L(A_{\rm glob})=1`$;
2. $`\big|\int h_N(\Psi^N_t(P_N\varphi))\,\mathrm d\mu_L-\int h_N(\Psi^N_t(P_N\varphi))\,\mathrm d\mu_{L,N}\big|\le\|f\|_\infty\epsilon_N\to0`$ (Lemma 7.3(b));
3. $`\int h_N(\Psi^N_t(P_N\varphi))\,\mathrm d\mu_{L,N}=\int h_N(P_N\varphi)\,\mathrm d\mu_{L,N}=\int f((\mathcal F_n\varphi)_{n\in\Lambda})\,\mathrm d\mu_{L,N}`$
   (Lemma 7.4; $`\mathcal F_n(P_N\varphi)=\mathcal F_n(\varphi)`$ for $`n\in\Lambda\subseteq S_N`$);
4. $`\int f((\mathcal F_n\varphi)_{n\in\Lambda})\,\mathrm d\mu_{L,N}\to`$ RHS (Lemma 7.3(b)). $`\square`$

**Corollary 9.2.** For $`\varphi\in A_{\rm glob}`$ write $`\Delta_kU(\varphi)(t,x):=\sum_{n\in B_k}\widehat{U(\varphi)(t)}(n)e_n(x)`$. For all
$`t,x\in\mathbb R`$, $`k\ge0`$, $`\lambda\gt 0`$, $`K\ge0`$:
```math
\mu_L\big(|\Delta_kU(\varphi)(t,x)|\gt \lambda\big)\le4\mathcal Z_L^{-1}e^{-\lambda^22^k/C_*},\qquad
\mu_L\big(\|U(\varphi)(t)\|_{H^\sigma}\gt K\big)\le\mathcal Z_L^{-1}C_Ge^{-K^2/4}.
```

*Proof.* Both events are preimages of the same Borel subsets of $`\mathbb C^{\mathbb Z_L}`$ as the events
$`\{|\Delta_k\varphi(x)|\gt \lambda\}`$, $`\{\mathcal N_\sigma(\varphi)\gt K\}`$, under the coefficient maps of Proposition 9.1. Apply
Lemmas 7.2 and 7.1. $`\square`$

> **Remark: no circularity.** Proposition 9.1 uses only the strong solutions
> $`U(\varphi)\in C(\mathbb R;H^\sigma)`$, the stationarity of the truncated low-mode law (Lemma 7.4) and Lemma 5.8. Joint continuity in $`(t,x)`$
> (Section 10) is derived *from* Proposition 9.1, as in the paper's argument at tex lines 1269–1292,
> where invariance converts space-time bounds into bounds for the Gibbs datum.

---

## 10. Joint continuity and the distributional equation

**Proposition 10.1 (joint continuity, $`\mu_L`$-a.s.).** For $`\varphi\in A_{\rm glob}`$ and $`T\in\mathbb N`$ put
```math
s_T(\varphi):=\sum_{k\ge0}\ \sup_{(t,x)\in[-T,T]\times[0,2\pi L]}|\Delta_kU(\varphi)(t,x)|\in[0,\infty],\qquad
A:=\{\varphi\in A_{\rm glob}:\ s_T(\varphi)\lt \infty\ \text{for all }T\in\mathbb N\}.
```
Then $`A`$ is Borel and $`\mu_L(A)=1`$. For $`\varphi\in A`$ the series $`\sum_k\Delta_kU(\varphi)(t,x)`$ converges
absolutely and uniformly on $`[-T,T]\times\mathbb R`$ for every $`T`$; its sum $`\Phi(\varphi)\in C(\mathbb R\times\mathbb R;\mathbb C)`$ is
$`2\pi L`$-periodic in $`x`$, and for every $`t\in\mathbb R`$ and $`n\in\mathbb Z_L`$,
$`\mathcal F_n(\Phi(\varphi)(t,\cdot))=\widehat{U(\varphi)(t)}(n)`$; i.e. $`\Phi(\varphi)(t,\cdot)`$ is the continuous representative of
$`U(\varphi)(t)`$. In particular $`\Phi(\varphi)(0,\cdot)=\varphi`$.

*Proof.* Fix $`\varphi\in A_{\rm glob}`$, $`u:=U(\varphi)`$, $`\tilde u`$ its $`C`$-representative.

*Step 1 (blocks; measurability).* Each $`\Delta_ku(t,x)`$ is a finite sum of products of the continuous
functions $`t\mapsto\widehat{u(t)}(n)`$ (Lemma 5.6) and $`e_n`$; so it is continuous on $`\mathbb R^2`$ and periodic in
$`x`$, and its supremum over $`[-T,T]\times[0,2\pi L]`$ equals the supremum over rational points. By
Corollary 8.2 each $`\varphi\mapsto\Delta_kU(\varphi)(t,x)`$ is Borel on $`A_{\rm glob}`$; hence $`s_T`$ and $`A`$ are Borel.

*Step 2 (time Hölder and spatial Lipschitz bounds).* Let $`m_T:=\sup_{|t|\le T}\|u(t)\|_2\lt \infty`$ and
$`\Lambda_T:=\int_{-T}^T\|\tilde u(r)\|_\infty^8\,\mathrm dr\lt \infty`$ ($`u\in Y([-T,T])`$). Let
$`C_L':=(2(L+1)/(2\pi L))^{1/2}`$, so that $`(2\pi L)^{-1/2}(\sharp B_k)^{1/2}\le C_L'2^{k/2}`$. For $`s,t\in[-T,T]`$ with
$`|t-s|\le1`$ and $`x,y\in\mathbb R`$:
```math
|\Delta_ku(t,x)-\Delta_ku(s,x)|\le C_L'2^{k/2}m_T\big(4^k|t-s|+(1+\Lambda_T)|t-s|^{1/2}\big),\qquad
|\Delta_ku(t,x)-\Delta_ku(t,y)|\le C_L'2^{3k/2}m_T|x-y| .
```
Indeed, by Lemma 5.6, $`|\widehat{u(t)}(n)-\widehat{u(s)}(n)|\le\big|\int_s^t(n^2|\widehat{u(r)}(n)|+|\widehat G(r,n)|)\,\mathrm dr\big|`$; sum over
$`n\in B_k`$ with $`|e_n|=(2\pi L)^{-1/2}`$ and use Cauchy–Schwarz in $`n`$:
$`\sum_{B_k}n^2|\widehat{u(r)}(n)|\le4^k(\sharp B_k)^{1/2}m_T`$ and
$`\sum_{B_k}|\widehat G(r,n)|\le(\sharp B_k)^{1/2}\|F(\tilde u(r))\|_2\le(\sharp B_k)^{1/2}m_T\|\tilde u(r)\|_\infty^{p-1}`$; finally
$`\int_s^t\|\tilde u\|_\infty^{p-1}\le|t-s|^\theta\Lambda_T^{(p-1)/8}\le|t-s|^{1/2}(1+\Lambda_T)`$. The last
inequality is the one place in this document where $`p\le5`$ is used: $`|t-s|^\theta\le|t-s|^{1/2}`$ for
$`|t-s|\le1`$ requires $`\theta\ge\frac12`$, i.e. $`p\le5`$, while $`\Lambda_T^{(p-1)/8}\le1+\Lambda_T`$ needs only
$`p\le9`$ (see the Remark at the end of §4). The spatial bound is Lemma 2.4
(third bound, $`M=2^k`$) and $`\|\Delta_ku(t)\|_2\le m_T`$.

*Step 3 (grids).* Let $`\Gamma_{k,T}`$ be the product of an equally spaced grid in $`[-T,T]`$ of mesh
$`\le2^{-8k}`$ and one in $`[0,2\pi L]`$ of mesh $`\le2^{-4k}`$; $`\sharp \Gamma_{k,T}\le(2T2^{8k}+1)(2\pi L2^{4k}+1)\le C_{L,T}2^{12k}`$.
By Step 2,
```math
\sup_{[-T,T]\times[0,2\pi L]}|\Delta_ku|\le\max_{\Gamma_{k,T}}|\Delta_ku|+3C_L'm_T(1+\Lambda_T)2^{-5k/2}.
```

*Step 4 (Borel–Cantelli via invariance).* The sets
$`E_{k,T}:=\{\varphi\in A_{\rm glob}:\max_{\Gamma_{k,T}}|\Delta_kU(\varphi)|\gt 2^{-k/4}\}`$ are Borel and, by Corollary 9.2,
$`\mu_L(E_{k,T})\le\sharp \Gamma_{k,T}\cdot4\mathcal Z_L^{-1}e^{-2^{k/2}/C_*}\le4\mathcal Z_L^{-1}C_{L,T}2^{12k}e^{-2^{k/2}/C_*}`$,
which is summable in $`k`$. By SF7, for $`\mu_L`$-a.e. $`\varphi\in A_{\rm glob}`$ only finitely many $`E_{k,T}`$ occur, and then
Step 3 gives $`s_T(\varphi)\lt \infty`$ (each of the finitely many exceptional terms is finite by continuity).
Intersecting over $`T\in\mathbb N`$, $`\mu_L(A)=1`$.

*Step 5 (the sum).* For $`\varphi\in A`$ the series converges uniformly on $`[-T,T]\times[0,2\pi L]`$, hence on
$`[-T,T]\times\mathbb R`$ by periodicity, so $`\Phi(\varphi)`$ is continuous and periodic in $`x`$. Integrating termwise against
$`\overline{e_n}`$ over $`[0,2\pi L]`$, only the block containing $`n`$ contributes:
$`\mathcal F_n(\Phi(\varphi)(t,\cdot))=\widehat{u(t)}(n)`$. At $`t=0`$ these are the coefficients of $`\varphi`$, so
$`\Phi(\varphi)(0,\cdot)=\varphi`$ by SF1 ($`\varphi\in C_{\rm per}`$). $`\square`$

**Lemma 10.2 ($`C^1`$ coefficients).** Let $`\varphi\in A`$ and $`w:=\Phi(\varphi)`$. Then $`t\mapsto w(t,\cdot)`$ is continuous
into $`C(\mathbb T_L)`$; for a.e. $`t`$, $`\tilde u(t)=w(t,\cdot)`$ where $`u=U(\varphi)`$; and for every $`n`$,
$`a_n(t):=\mathcal F_n(w(t,\cdot))`$ is $`C^1`$ with
```math
a_n'(t)=-in^2a_n(t)-i\,c_n(t),\qquad c_n(t):=\mathcal F_n\big(F(w(t,\cdot))\big)\ \text{continuous in }t .
```

*Proof.* $`w`$ is uniformly continuous on $`[-T,T]\times[0,2\pi L]`$, which gives continuity into $`C(\mathbb T_L)`$, and
then continuity of $`t\mapsto F(w(t,\cdot))`$ into $`C(\mathbb T_L)`$ and of $`c_n`$. For a.e. $`t`$, $`\tilde u(t)=u(t)`$ in $`L^2`$, and
$`w(t,\cdot)=u(t)`$ in $`L^2`$ (Proposition 10.1); both are continuous, so they are equal, and
$`\widehat G(t,n)=c_n(t)`$ for a.e. $`t`$. The integrated identity of Lemma 5.6 now has a continuous integrand. $`\square`$

**Proposition 10.3 ($`\Phi(\varphi)`$ is a periodic solution).** For every $`\varphi\in A`$, $`w:=\Phi(\varphi)`$ is a periodic
solution with datum $`\varphi`$ in the sense of Theorem P.

*Proof.* Continuity, periodicity and $`w(0,\cdot)=\varphi`$ are in Proposition 10.1. Let
$`\psi\in C_c^\infty(\mathbb R^2;\mathbb C)`$ with support in $`[-T_0,T_0]\times[-X_0,X_0]`$ and set
$`\psi^{\rm per}(t,x):=\sum_{m\in\mathbb Z}\psi(t,x+2\pi Lm)`$ (locally finite), which is smooth, periodic in $`x`$, supported in
$`|t|\le T_0`$, and commutes with $`\partial_t,\partial_x`$. For every $`g\in C(\mathbb R^2)`$ periodic in $`x`$,
$`\int_{\mathbb R}g(t,x)\psi(t,x)\,\mathrm dx=\int_0^{2\pi L}g(t,x)\psi^{\rm per}(t,x)\,\mathrm dx`$ (split $`\mathbb R`$ into periods). So the weak
formulation is equivalent to
```math
\int_{\mathbb R}\int_0^{2\pi L}w\,(-i\partial_t\psi^{\rm per}+\partial_x^2\psi^{\rm per})\,\mathrm dx\,\mathrm dt=\int_{\mathbb R}\int_0^{2\pi L}F(w)\,\psi^{\rm per}\,\mathrm dx\,\mathrm dt. \tag{10.1}
```
Let $`b_n(t):=\mathcal F_n(\psi^{\rm per}(t,\cdot))`$. Then $`b_n\in C_c^\infty(\mathbb R)`$, $`b_n'=\mathcal F_n(\partial_t\psi^{\rm per})`$,
$`\mathcal F_n(\partial_x^2\psi^{\rm per})=-n^2b_n`$, and (integrating by parts in $`x`$ four times)
$`\sup_t(|b_n(t)|+|b_n'(t)|)\le C_\psi\langle n\rangle^{-4}`$. By the bilinear Parseval identity (SF1), for each $`t`$ the
inner integrals in (10.1) equal $`\sum_na_n(t)\big(-ib_{-n}'(t)-n^2b_{-n}(t)\big)`$ and $`\sum_nc_n(t)b_{-n}(t)`$, with
$`a_n,c_n`$ from Lemma 10.2. For each $`n`$, integration by parts in $`t`$ and Lemma 10.2 give
```math
\int a_n(-ib_{-n}')\,\mathrm dt=i\int a_n'b_{-n}\,\mathrm dt=\int(n^2a_n+c_n)b_{-n}\,\mathrm dt,\quad\text{i.e.}\quad
\int a_n(-ib_{-n}'-n^2b_{-n})\,\mathrm dt=\int c_nb_{-n}\,\mathrm dt .
```
Summing over $`n`$ and exchanging sum and integral (allowed since $`|a_n(t)|\le\|w(t,\cdot)\|_2`$ and
$`|c_n(t)|\le\|F(w(t,\cdot))\|_2`$ are bounded on $`[-T_0,T_0]`$ and $`\sum_n\langle n\rangle^{2}\langle n\rangle^{-4}\lt \infty`$) gives (10.1). $`\square`$

> **Remark: why not "linear part plus Duhamel term".** The Duhamel term is only
> known to lie in $`C_tH^\sigma`$, $`\sigma\lt 1/2`$, and gaining the missing regularity would require a
> nonlinear smoothing estimate (multilinear, $`X^{s,b}`$-type), which this argument avoids. The
> free evolution of the Gibbs datum alone is a.s. jointly continuous (by the space-time version of the
> grid argument of Lemma 7.2), but that does not help with the Duhamel term. The invariance argument
> above treats the whole solution at once and needs only (i) Proposition 9.1, (ii) the coefficient
> equation with $`L^1_t`$ forcing, and (iii) the a priori facts $`u\in C_tL^2_x\cap L^8_tL^\infty_x`$ locally, all
> available without continuity. It is a crude version (no Hölder exponents, no moment bounds) of the
> paper's argument at tex lines 1248–1314.

---

## 11. Uniqueness among continuous periodic solutions

**Theorem 11.1 (U).** Let $`\varphi\in C_{\rm per}`$ and let $`u,w`$ be periodic solutions with datum $`\varphi`$ (in the
sense of Theorem P). Then $`u=w`$.

*Proof.* *Step 1 (coefficients are $`C^1`$).* Let $`u`$ be any periodic solution with datum $`\varphi`$, $`n\in\mathbb Z_L`$,
$`a(t):=\mathcal F_n(u(t,\cdot))`$ and $`b(t):=\mathcal F_n(F(u(t,\cdot)))`$; both are continuous because $`u`$ is uniformly
continuous on compact sets. Take $`\chi`$ from SF12 and, for $`\vartheta\in C_c^\infty(\mathbb R)`$, the test function
$`\psi(t,x):=\vartheta(t)\chi(x)\overline{e_n(x)}\in C_c^\infty(\mathbb R^2;\mathbb C)`$. For continuous $`g`$ that is periodic in $`x`$,
$`g\overline{e_n}`$ is periodic (because $`n\in\mathbb Z_L`$), so
$`\int_{\mathbb R}g\chi\overline{e_n}\,\mathrm dx=\int_0^{2\pi L}g\overline{e_n}\sum_m\chi(\cdot+2\pi Lm)\,\mathrm dx=\mathcal F_n(g)`$. Moreover
$`\partial_x^2(\chi\overline{e_n})=(\chi''-2in\chi'-n^2\chi)\overline{e_n}`$ and $`\sum_m\chi'(\cdot+2\pi Lm)=\sum_m\chi''(\cdot+2\pi Lm)=0`$
(derivatives of the constant $`1`$; the sums are locally finite), so
$`\int_{\mathbb R}g\,\partial_x^2(\chi\overline{e_n})\,\mathrm dx=-n^2\mathcal F_n(g)`$. By Fubini the weak formulation with this $`\psi`$ reads
```math
\int_{\mathbb R}\big(-i\vartheta'(t)a(t)-n^2\vartheta(t)a(t)\big)\,\mathrm dt=\int_{\mathbb R}\vartheta(t)b(t)\,\mathrm dt\qquad\forall\vartheta\in C_c^\infty(\mathbb R),
```
i.e. $`\int a\vartheta'=-\int\big(-i(n^2a+b)\big)\vartheta`$. By SF11, $`a\in C^1`$ and $`a'=-in^2a-ib`$; also $`a(0)=\mathcal F_n(\varphi)`$.

*Step 2 (Gronwall).* Let $`d:=u-w`$, $`d_n(t):=\mathcal F_n(d(t,\cdot))`$, $`G(t):=F(u(t,\cdot))-F(w(t,\cdot))`$,
$`g_n(t):=\mathcal F_n(G(t))`$. By Step 1, $`d_n\in C^1`$, $`d_n(0)=0`$, $`d_n'=-in^2d_n-ig_n`$, hence
$`(|d_n|^2)'=2\mathrm{Re}(\overline{d_n}d_n')=2\mathrm{Im}(\overline{d_n}g_n)`$. Fix $`\tau\gt 0`$ and
$`M_\tau:=\max_{[-\tau,\tau]\times[0,2\pi L]}\max(|u|,|w|)\lt \infty`$. By Lemma 4.1(b), $`|G(t,x)|\le pM_\tau^{p-1}|d(t,x)|`$, so
$`\|G(t)\|_2\le pM_\tau^{p-1}\|d(t)\|_2`$ for $`|t|\le\tau`$. Let $`e(t):=\|d(t,\cdot)\|_{L^2(0,2\pi L)}^2=\sum_n|d_n(t)|^2`$ (SF1), a
continuous function. For $`t\in[0,\tau]`$, $`|d_n(t)|^2=\int_0^t2\mathrm{Im}(\overline{d_n}g_n)\,\mathrm ds`$; since
$`\sum_n\int_0^t|d_n||g_n|\le\int_0^t\|d(s)\|_2\|G(s)\|_2\,\mathrm ds\lt \infty`$, summation and integration may be exchanged:
```math
e(t)=\int_0^t2\mathrm{Im}\sum_n\overline{d_n(s)}g_n(s)\,\mathrm ds\le2\int_0^t\|d(s)\|_2\|G(s)\|_2\,\mathrm ds\le2pM_\tau^{p-1}\int_0^te(s)\,\mathrm ds .
```
SF10 gives $`e\equiv0`$ on $`[0,\tau]`$; the same computation on $`[-\tau,0]`$ (applied to $`t\mapsto e(-t)`$) gives
$`e\equiv0`$ there. So $`d(t,\cdot)=0`$ in $`L^2`$, hence everywhere (continuity, periodicity), for all $`t`$. $`\square`$

> **Remark.** (U) is proved directly in the solution class of Theorem P (the predicate
> `InfiniteVolume.IsPeriodicNLSSolution`; Deviation 4) and does not use $`H^\sigma`$, Strichartz
> estimates or the class $`Y`$. One might expect that continuous periodic solutions "lie in the
> Strichartz class locally in time, so the two notions agree". This is true for the $`L^8_tL^\infty_x`$ component (continuity on
> compacts), but not for the $`C_tH^\sigma`$ component when the datum $`\varphi`$ is merely continuous and not in
> $`H^\sigma`$. The agreement of the two notions is not needed: the Strichartz solution, made continuous
> (Proposition 10.1), is itself a periodic solution in the sense of Theorem P (Proposition 10.3), and
> Theorem 11.1 then identifies it with any other one. Uniqueness inside $`Y`$ (Lemma 5.4) is used
> only to glue local Strichartz solutions.

---

## 12. Measurability and proof of Theorem P

**Lemma 12.1 (Fourier coefficients determine laws).** Let $`\rho_1,\rho_2`$ be Borel probability measures on
$`C(\mathbb R;\mathbb C)`$ with $`\rho_1(C_{\rm per})=\rho_2(C_{\rm per})=1`$ and $`\mathcal F_*\rho_1=\mathcal F_*\rho_2`$. Then $`\rho_1=\rho_2`$.

*Proof.* *Claim:* for each $`x\in\mathbb R`$ there is a Borel $`f_x:\mathbb C^{\mathbb Z_L}\to\mathbb C`$ with $`\psi(x)=f_x(\mathcal F(\psi))`$
for all $`\psi\in C_{\rm per}`$. Indeed, for $`0\lt h\lt 2\pi L`$ let $`\kappa_{x,h}`$ be the periodization of $`\mathbf 1_{[x,x+h]}`$.
By Parseval, $`\frac1h\int_x^{x+h}\psi=\frac1h\sum_n\mathcal F_n(\psi)\overline{\widehat{\kappa_{x,h}}(n)}`$ (a convergent series), and
this tends to $`\psi(x)`$ as $`h\downarrow0`$ by continuity. Put $`f_x(a):=\lim_{m\to\infty}\lim_{K\to\infty}m\sum_{|n|\lt K}a_n\overline{\widehat{\kappa_{x,1/m}}(n)}`$
where both limits exist ($`m\gt 1/(2\pi L)`$), and $`f_x(a):=0`$ otherwise; this is Borel (limits of continuous
functions; the convergence set is Borel).

Let $`\mathcal A`$ be the family of Borel $`B\subseteq C(\mathbb R;\mathbb C)`$ for which there is a Borel $`B'\subseteq\mathbb C^{\mathbb Z_L}`$ with
$`B\cap C_{\rm per}=\mathcal F^{-1}(B')\cap C_{\rm per}`$. $`\mathcal A`$ is a $`\sigma`$-algebra (complements:
$`B^c\cap C_{\rm per}=\mathcal F^{-1}(B'^c)\cap C_{\rm per}`$; unions: take unions of the $`B'`$), and it contains
$`\{\psi:\psi(x)\in O\}`$ for $`O\subseteq\mathbb C`$ open (take $`B'=f_x^{-1}(O)`$). By SF9, $`\mathcal A`$ contains all Borel sets.
For Borel $`B`$: $`\rho_i(B)=\rho_i(B\cap C_{\rm per})=\rho_i(\mathcal F^{-1}(B'))=(\mathcal F_*\rho_i)(B')`$, which does not depend on $`i`$. $`\square`$

**Lemma 12.2 (Borel measurability).** Define $`\Phi(\varphi)`$ by Proposition 10.1 for $`\varphi\in A`$ and
$`\Phi(\varphi):=0`$ for $`\varphi\notin A`$. Then $`A`$ is Borel, $`\Phi:C(\mathbb R;\mathbb C)\to C(\mathbb R^2;\mathbb C)`$ is Borel, and for
each $`t`$ the map $`\varphi\mapsto\Phi(\varphi)(t,\cdot)\in C(\mathbb R;\mathbb C)`$ is Borel.

*Proof.* $`A`$ is Borel by Proposition 10.1. By SF9 (for $`X=\mathbb R^2`$) it suffices that each
$`\varphi\mapsto\Phi(\varphi)(t,x)`$ is Borel. Two separate limits are used (§0.2, item 9).
(i) *Coefficients.* For fixed $`(t,n)`$, $`\varphi\mapsto\widehat{U(\varphi)(t)}(n)=\lim_N\widehat{v_N(t)}(n)`$,
$`v_N(t)=\Psi^N_t(P_N\varphi)`$, is Borel on $`A_{\rm glob}`$, as a pointwise limit of continuous maps
(Corollary 8.2). (ii) *Evaluations.* For fixed $`(t,x)`$ and $`\varphi\in A`$,
```math
\Phi(\varphi)(t,x)=\lim_{K\to\infty}\sum_{k\le K}\Delta_kU(\varphi)(t,x)=\lim_{K\to\infty}\sum_{k\le K}\sum_{n\in B_k}\widehat{U(\varphi)(t)}(n)\,e_n(x)
```
(Proposition 10.1), a pointwise limit of finite sums of the Borel functions of (i); so
$`\varphi\mapsto\Phi(\varphi)(t,x)`$ is Borel on the Borel set $`A`$. On $`A^c`$ it is $`0`$ (extension by zero). No
convergence of the Galerkin flows at fixed $`(t,x)`$ is used. Finally $`w\mapsto w(t,\cdot)`$ is continuous
from $`C(\mathbb R^2;\mathbb C)`$ to $`C(\mathbb R;\mathbb C)`$ (compact-open topologies). $`\square`$

### 12.3 Proof of Theorem P

- **(U)** is Theorem 11.1.
- **(E).** $`A`$ (Proposition 10.1) is Borel with $`\mu_L(A)=1`$; $`\Phi`$ is Borel (Lemma 12.2); for $`\varphi\in A`$,
  $`\Phi(\varphi)`$ is a periodic solution with datum $`\varphi`$ (Proposition 10.3).
- **(I).** Fix $`t\in\mathbb R`$ and let $`\rho_t`$ be the pushforward of $`\mu_L`$ under $`\varphi\mapsto\Phi(\varphi)(t,\cdot)`$ (Borel by
  Lemma 12.2). Every $`\Phi(\varphi)(t,\cdot)`$ is periodic, so $`\rho_t(C_{\rm per})=1`$; also $`\mu_L(C_{\rm per})=1`$. For
  $`\varphi\in A`$, $`\mathcal F(\Phi(\varphi)(t,\cdot))=(\widehat{U(\varphi)(t)}(n))_n`$ (Proposition 10.1). Since $`\mu_L(A)=1`$,
  Proposition 9.1 gives $`\mathcal F_*\rho_t=\mathcal F_*\mu_L`$. Lemma 12.1 gives $`\rho_t=\mu_L`$. $`\blacksquare`$

### 12.4 Consequences used downstream (not part of Theorem P)

**Corollary 12.3 (flow property and stationarity).** (a) For $`t_1\in\mathbb R`$ let
$`A_{t_1}:=\{\varphi\in A:\Phi(\varphi)(t_1,\cdot)\in A\}`$. Then $`\mu_L(A_{t_1})=1`$ and
$`\Phi(\Phi(\varphi)(t_1,\cdot))(t,x)=\Phi(\varphi)(t+t_1,x)`$ for $`\varphi\in A_{t_1}`$ and all $`(t,x)`$.
(b) For every $`t_1`$, the law under $`\mu_L`$ of $`(t,x)\mapsto\Phi(\varphi)(t+t_1,x)`$ (a random element of
$`C(\mathbb R^2;\mathbb C)`$) equals the law of $`\Phi(\varphi)`$.

*Proof.* (a) $`\mu_L(A_{t_1})=1`$ by (I). Time translation preserves the weak formulation (substitute
$`\psi(t-t_1,x)`$), so $`(t,x)\mapsto\Phi(\varphi)(t+t_1,x)`$ is a periodic solution with datum $`\Phi(\varphi)(t_1,\cdot)\in A`$; by
(U) it equals $`\Phi(\Phi(\varphi)(t_1,\cdot))`$. (b) By (a) the shifted process equals $`\Phi(\psi)`$ with
$`\psi=\Phi(\varphi)(t_1,\cdot)`$ $`\mu_L`$-a.s., and $`\psi`$ has law $`\mu_L`$ by (I). $`\square`$

This is the space-time stationarity used at tex line 1240 (time part); spatial translation
equivariance follows the same way from (U) and the translation invariance of $`\mu_L`$ (which follows
from (G): translation by $`y`$ multiplies $`\gamma_n`$ by $`e^{iny}`$, and $`V`$ is translation invariant).

---

## 13. Constants and their dependence

| Constant | Defined in | Depends on |
|---|---|---|
| $`\theta=1-\frac{p-1}8`$, $`\gamma=(p-1)/\theta`$ | §1.1, §5 | $`p`$ ($`\theta\ge\frac12`$ iff $`p\le5`$; used in Prop. 10.1, Step 2) |
| $`d_N=\sharp S_N\le2NL+1`$ (also the bound $`\Vert P_N\Vert _{C(\mathbb T_L)\to C(\mathbb T_L)}\le d_N`$) | §1.1, Lemma 4.4 | $`L`$; and $`N`$ |
| $`c_1,c_2`$ | Lemma 2.3 | $`\sigma`$ (not on $`L`$) |
| $`C_B(\ell)`$ | Lemma 3.2 | $`L,\ell`$ |
| $`C_S(\ell)`$ | Lemma 3.3 | $`L,\sigma,\ell`$ |
| $`C_1=1+C_S(2)`$ | Lemma 3.5 | $`L,\sigma`$ |
| $`C_F`$, $`C_F'`$, $`C_N`$ | Lemmas 4.2–4.4 | $`p,\sigma`$ |
| $`c_0`$; $`\delta(K)`$ | §5 | $`p,L,\sigma`$; and $`K`$ |
| $`C_G`$ | Lemma 7.1 | $`L,\sigma`$ |
| $`\mathcal Z_L`$ | §1.2 | $`p,L`$ |
| $`\mathcal Z_N`$, $`\epsilon_N`$, $`N_0`$ | Lemma 7.3 | $`p,L`$; and $`N`$ |
| $`C_*`$, $`C_L'`$ | Lemma 7.2, Prop. 10.1 | $`L`$ |
| $`K(T,\varepsilon)`$, $`J`$ | Prop. 8.1 | $`p,L,\sigma,T,\varepsilon`$ |
| $`C_{L,T}`$ | Prop. 10.1 | $`L,T`$ |
| $`m_T(\varphi)`$, $`\Lambda_T(\varphi)`$ | Prop. 10.1 | the datum $`\varphi`$ (finite for $`\varphi\in A_{\rm glob}`$) |

No constant needs to be uniform in $`L`$: the downstream argument (tex lines 1205–1340 and §§5–6 of the
paper) uses the periodic flow only through invariance, the equation, (U) and measurability; all
uniform-in-$`L`$ bounds come from the measure estimates of the paper's Section 3.

---

## 14. Remarks (collected)

1. **The free field and (G)** (§1.2). Only the law of the Fourier coefficients of $`\mathfrak g_L`$ is
   used. Lemma 1.1 derives (G) from the definition of $`\mathfrak g_L`$ in the
   formalization: the limit of the partial sums of (1.3) is realized as a Borel map $`W`$ on the
   coefficient space, its coefficients are identified through the cutoff $`|k|\le2^m`$, and the
   product measure is pushed forward. Its inputs are the theorem `gff_series_converges_ae`, for
   almost-sure convergence, and the identification `gff L` $`=W_*\mathbb P`$, which follows directly
   from `Measure.map_congr` and also from the characterization theorem `gff_characterization`. The
   grid argument of Lemma 7.2, run on the coefficient space with the blocks $`2^{m-1}\lt |k|\le2^m`$, is a
   natural route to prove `gff_series_converges_ae` (not carried out here).
2. **(U) and the Strichartz class** (Remark in §11). The statement "continuous periodic solutions lie in
   the Strichartz class locally in time" is accurate only for the $`L^8_tL^\infty_x`$ part. (U) is proved
   directly for continuous periodic solutions; no comparison of solution classes is needed.
3. **Joint continuity** (§§9–10): invariance is first proved for
   the laws of Fourier coefficients, without continuity, and is then used, with the coefficient equation
   and Borel–Cantelli on space-time grids, to sum the dyadic blocks uniformly. Neither the free evolution
   nor the Duhamel term is shown to be continuous separately.
4. **One regularity index** (Remark in §5): the stability estimate is qualitative (dominated convergence
   for $`(1-P_N)F(u)`$ with $`u`$ the full solution), so no $`\sigma'\gt \sigma`$ is needed.
5. **Bernstein by squaring** (Remark in §3): no kernels or smooth Littlewood–Paley cutoffs anywhere.
6. **Dyadic truncations only** (Remark in §7). The truncated Gibbs measures
   $`\mu_{L,N}=\mathcal Z_N^{-1}e^{-V(P_N\varphi)}\mathfrak g_L`$ (sharp projection) converge to $`\mu_L`$ in total
   variation (Lemma 7.3). They are not themselves invariant under $`\varphi\mapsto\Psi^N_t(P_N\varphi)`$; the
   invariant objects are the finite-dimensional Gibbs measures $`\nu_N=(P_N)_*\mu_{L,N}`$ on $`E_N`$
   (Lemmas 6.2, 7.4).
7. **Range of $`p`$.** Theorem P is claimed for $`3\le p\le5`$ only. The bound $`p\le5`$ is used in exactly one
   place, Proposition 10.1, Step 2 ($`\theta\ge\frac12`$); everything else needs only $`3\le p\lt 9`$ (and
   $`2\le p\lt 9`$ with another constant in Lemma 4.1(c)). The argument does not work verbatim for
   $`5\lt p\lt 9`$; a possible extension by finer time meshes is sketched, but not claimed, in the Remark at
   the end of §4.
8. **Measurability.** A natural alternative is to argue that "the flow is continuous on $`H^\sigma`$-balls, hence
   measurable". Here
   measurability is obtained from two separate limits (§0.2, item 9): the Fourier coefficients of the
   strong solution are pointwise limits of the continuous Galerkin coefficient maps (Corollary 8.2), and
   the evaluations $`\Phi(\varphi)(t,x)`$ are limits of finite spectral sums of these coefficients
   (Lemma 12.2). The solution map is *not* a pointwise limit of the Galerkin flows in
   $`C(\mathbb R^2;\mathbb C)`$: Lemma 5.8 gives convergence only in $`C_tH^\sigma`$ and $`L^8_tC_x`$. This route
   avoids describing the (non-open) domain of global existence. Continuity of the full flow on
   $`H^\sigma`$-balls up to the local existence time does follow from Lemmas 3.5–4.4 by the same
   contraction argument, if wanted.
9. **Negative times** are handled two-sidedly (Remark in §8); conjugation symmetry is not used.
10. **Downstream use.** For $`\varphi\in A`$, $`\Phi(\varphi)`$ is the unique periodic solution (by (U)), so "the unique
    global solution $`u_L`$" of tex line 92 is $`\Phi(\varphi_L)`$ almost surely. Corollary 12.3 adds the flow property
    and the (time) stationarity used at tex line 1240.
11. **Delicate points:** the density argument in
    Lemma 3.6 (the Duhamel operator is defined as an $`H^\sigma`$-valued integral and its $`L^8_tC_x`$-component
    is obtained only by approximation); and the use of SF4 for $`C^1`$-dependence on initial data and
    Liouville's formula (standard; see §15, interface I5, formalized in
    [`InfiniteVolume/ODE/`](../../InfiniteVolume/ODE/)). The measurability bookkeeping of Lemma 4.4(a)
    uses an explicit representative on an explicit measurable full-measure set and finite Fourier
    projections instead of Pettis's theorem.

---

## 15. Formalization notes

The formal proof is cut at the explicit interfaces I1–I9 of §15.2; §15.1 lists the carriers and
§15.3 the Lean declarations for the main results. No interface assumes that an arbitrary continuous
periodic function lies in $`H^\sigma`$: $`H^\sigma`$-regularity enters only through the strong solutions of
§5 and the measure estimates of §7.

### 15.1 Carriers

- Torus: `AddCircle (2*π*L)`. Transport to $`2\pi L`$-periodic functions on $`\mathbb R`$, the carrier
  `C(ℝ, ℂ)` of the main statements, only at the interfaces I1, I2 and I8.
- Index all Fourier objects by $`k\in\mathbb Z`$ with $`n=k/L`$ (never $`\mathbb Z_L`$ as a type); weights
  $`\langle k/L\rangle`$.
- $`H^\sigma`$: a weighted $`\ell^2`$ space over $`\mathbb Z`$ (e.g. a subtype of `lp (fun _ : ℤ ↦ ℂ) 2` after
  multiplying by $`\langle k/L\rangle^\sigma`$); $`S(t)`$, $`P_N`$, $`\Delta_k`$ are diagonal multipliers.
- `ℝ≥0∞`-valued quantities where suprema may be infinite ($`\mathcal N_\sigma`$, $`s_T`$).

### 15.2 Interfaces

**I1 (measurable GFF realization and coefficient law; Lemma 1.1).** Established before any use of
(G). Lean shape: for $`L\gt 0`$ there are a measurable set $`B_{\rm cv}\subseteq(\mathbb Z\to\mathbb C)`$ with
$`\mathbb P(B_{\rm cv})=1`$ and a measurable $`W:(\mathbb Z\to\mathbb C)\to C(\mathbb R,\mathbb C)`$ such that
$`S_m(g)\to W(g)`$ for $`g\in B_{\rm cv}`$, $`W(g)`$ is $`2\pi L`$-periodic for every $`g`$,
$`\mathcal F_{k/L}(W(g))=g_k/\langle k/L\rangle`$ for $`g\in B_{\rm cv}`$ and $`k\in\mathbb Z`$, and `gff L = P.map W`.
Consequences proved once: `gff L` is a probability measure, gives mass $`1`$ to the periodic functions,
and `(gff L).map Γ = P` for the scaled coefficient map $`\Gamma`$. Inputs: `gff_series_converges_ae`
(for $`\mathbb P(B_{\rm cv})=1`$) and either `gff_characterization` or `Measure.map_congr` (for `gff L = P.map W`).

**I2 (Fourier normalization).** Mathlib's `fourierCoeff` integrates against the Haar probability
measure `haarAddCircle`, with characters `fourier k`, $`x\mapsto e^{2\pi ikx/(2\pi L)}=e^{i(k/L)x}`$. The
document's orthonormal coefficients for Lebesgue measure on $`[0,2\pi L]`$ are, for $`\varphi\in C_{\rm per}`$
with induced function $`\varphi^\circ`$ on the circle,
```math
\mathcal F_{k/L}(\varphi)=\sqrt{2\pi L}\;\texttt{fourierCoeff}\ \varphi^\circ\ k,\qquad
e_{k/L}=(2\pi L)^{-1/2}\,\texttt{fourier}\ k,\qquad
\int_0^{2\pi L}|f|^2\,\mathrm dx=2\pi L\int|f^\circ|^2\,\mathrm d\,\texttt{haarAddCircle}.
```
Prove these once (from `fourierCoeff_eq_intervalIntegral`), convert `tsum_sq_fourierCoeff` and
`hasSum_fourier_series_L2` into SF1 in the document's normalization, and never mix the two
normalizations elsewhere.

**I3 (the space $`Y(I)`$; Lemma 3.4(d)).** For every nonempty compact interval $`I`$ (singletons included),
define $`Y(I)`$ as the closed compatibility subspace
```math
\{(u,w)\in C(I;H^\sigma)\times L^8(I;C(\mathbb T_L)):\ \iota_1u=\iota_2w\ \text{in }L^8(I;L^2)\}
```
with the sum norm. This packages completeness (a closed subspace of a product of Banach spaces) and
representative independence: the second component is an `Lp` class, and representatives are chosen
only inside I4. (In Lean, $`Y(I)`$ is described by an explicit-representative predicate
`InfiniteVolume.Periodic.IsYRep` with norm `InfiniteVolume.Periodic.yNorm`; bundled `Lp` spaces appear
only inside the completeness proof.)

**I4 (nonlinear measurability, separate from nonlinear estimates; Lemma 4.4).**
(a) Measurability: given a strongly measurable $`\tilde u:I\to C(\mathbb T_L)`$ and a measurable
full-measure set $`E\subseteq I`$ with $`\tilde u(s)\in H^\sigma`$ for $`s\in E`$, the map
$`\mathbf 1_E\,QF(\tilde u)`$ is strongly measurable into $`H^\sigma`$, as the pointwise limit of the maps
$`\mathbf 1_E\,P_{2^m}QF(\tilde u)`$, which are finite sums of measurable scalar coefficients times fixed
vectors (`stronglyMeasurable_of_tendsto`). Each fixed $`P_N`$ is bounded on $`C(\mathbb T_L)`$; no bound
uniform in $`N`$ is used.
(b) Pointwise estimates for single functions (Lemmas 4.1–4.3), with no measurability.
(c) Integration in time: three-factor Hölder and dominated convergence.

**I5 (finite-dimensional ODE infrastructure, independent of everything else).** Separate general
results on $`\mathbb R^d`$:
(a) global continuation for a locally Lipschitz field whose maximal solutions stay in compact sets;
(b) the global flow: continuity in $`(t,a)`$, the group property, $`\Psi_t`$ a homeomorphism with inverse
$`\Psi_{-t}`$;
(c) $`C^1`$ dependence on initial data and the variational equation for $`D\Psi_t`$;
(d) Liouville's identity $`(\det Y)'=\mathrm{tr}A\cdot\det Y`$ for linear systems $`\dot Y=AY`$, and its
consequence $`\det D\Psi_t\equiv1`$ for divergence-free $`C^1`$ fields;
(e) invariance of a density $`\rho`$ with $`\rho\circ\Psi_t=\rho`$, by change of variables.
Lemma 6.1 then reduces to the Hamiltonian computation and the conservation laws, and Lemma 6.2 to (e)
plus the Gaussian density computation.

**I6 (deterministic continuation, extracted from Proposition 8.1).** Let $`K\ge1`$, $`\delta=\delta(K)`$,
$`J\in\mathbb N`$, $`\varphi\in H^\sigma`$, and let $`\mathcal N`$ be an infinite set of dyadic $`N`$ such that
$`\|\Psi^N_{j\delta}(P_N\varphi)\|_{H^\sigma}\le K`$ for all $`N\in\mathcal N`$ and $`|j|\le J`$. Then there is a
strong solution $`u`$ on $`[-J\delta,J\delta]`$ with $`u(0)=\varphi`$, $`\|u(j\delta)\|_{H^\sigma}\le K`$ and
$`\Psi^N_{j\delta}(P_N\varphi)\to u(j\delta)`$ along $`\mathcal N`$, for $`|j|\le J`$. (Proof: the "Existence"
part of Proposition 8.1; no probability.) The probabilistic good-set estimate
$`\mu_L(G(T,\varepsilon))\ge1-\varepsilon`$ is a separate lemma that uses only Lemmas 7.1, 7.3, 7.4 and SF7.

**I7 (random-series block lemma, extracted from Proposition 10.1; reusable).** Let
$`(\Omega,\mathcal A,\mathbb P)`$ be a probability space, $`T,\ell\gt 0`$, and for $`k\ge0`$ let
$`X_k:\Omega\times[-T,T]\times[0,\ell]\to\mathbb C`$ satisfy:
(i) *measurable continuous blocks*: $`X_k(\omega,\cdot,\cdot)`$ is continuous for every $`\omega`$, and
$`\omega\mapsto X_k(\omega,t,x)`$ is measurable for every $`(t,x)`$;
(ii) *deterministic pathwise moduli*: there are $`\beta\ge0`$, $`\theta_0\in(0,1]`$ and
$`R:\Omega\to[0,\infty)`$ (finite everywhere; neither measurability nor moments of $`R`$ are needed) with
$`|X_k(\omega,t,x)-X_k(\omega,s,y)|\le R(\omega)2^{\beta k}(|t-s|^{\theta_0}+|x-y|)`$ whenever $`|t-s|\le1`$;
(iii) *fixed-point probability tails*: $`\mathbb P(|X_k(t,x)|\gt \lambda)\le C_0\exp(-\lambda^22^k/C_0)`$ for all
$`k,t,x,\lambda`$.
Then $`\sum_k\sup_{[-T,T]\times[0,\ell]}|X_k(\omega,\cdot,\cdot)|\lt \infty`$ for $`\mathbb P`$-a.e. $`\omega`$. Proof:
grids with time mesh $`2^{-ak}`$ and space mesh $`2^{-a'k}`$, where $`a\theta_0\gt \beta`$ and $`a'\gt \beta`$; union
bound at the threshold $`2^{-k/4}`$; Borel–Cantelli (`measure_limsup_atTop_eq_zero`). Proposition 10.1 is
the instance $`\Omega=A_{\rm glob}`$ with $`\mu_L`$, $`X_k=\Delta_kU(\varphi)`$, $`\ell=2\pi L`$, $`\beta=\frac52`$,
$`\theta_0=\frac12`$, $`R=2C_L'm_T(1+\Lambda_T)`$ (Step 2, which uses $`p\le5`$),
$`C_0=\max\{4\mathcal Z_L^{-1},C_*\}`$ (Corollary 9.2), $`a=8`$, $`a'=4`$ (Step 3). The same lemma with
$`\theta_0=\theta`$ and a finer time mesh would serve the extension sketched at the end of §4.

**I8 (weak-formulation interface; independent of the PDE analysis).** For
$`u\in C(\mathbb R\times\mathbb R;\mathbb C)`$, $`2\pi L`$-periodic in $`x`$, and $`\psi\in C_c^\infty(\mathbb R^2;\mathbb C)`$:
(a) the two integrals in `IsDistributionalNLSSolution` are Bochner integrals over `ℝ × ℝ` with
respect to the product Lebesgue measure; the integrands are continuous with compact support, hence
integrable, and by Fubini they equal the iterated integrals $`\int_{\mathbb R}\int_{\mathbb R}\cdots\,\mathrm dx\,\mathrm dt`$
used in Proposition 10.3 and Theorem 11.1;
(b) for $`z=(t,x)`$, `fderiv ℝ ψ z (1, 0)` $`=\partial_t\psi(z)`$ and
`fderiv ℝ (fun w ↦ fderiv ℝ ψ w (0, 1)) z (0, 1)` $`=\partial_x^2\psi(z)`$, and
`((‖u z‖ ^ (p - 1) : ℝ) : ℂ) * u z` $`=F(u(z))`$; so the identity of `IsDistributionalNLSSolution` is
$`\iint u(-i\partial_t\psi+\partial_x^2\psi)=\iint F(u)\psi`$;
(c) periodization: $`\int_{\mathbb R}g(t,x)\psi(t,x)\,\mathrm dx=\int_0^{2\pi L}g\,\psi^{\rm per}\,\mathrm dx`$ for $`g`$
continuous and periodic in $`x`$, with $`\psi^{\rm per}`$ smooth, periodic in $`x`$ and compactly supported in
$`t`$ (Proposition 10.3); the test functions $`\vartheta(t)\chi(x)\overline{e_n(x)}`$ of Theorem 11.1 are smooth
with compact support (SF12);
(d) the periodicity and initial-value clauses of `IsPeriodicNLSSolution` are pointwise and are matched
directly.
Proposition 10.3 and Theorem 11.1 use the predicates `IsDistributionalNLSSolution` and
`IsPeriodicNLSSolution` only through I8.

**I9 (ordering constraints).** Theorem 11.1 (unconditional uniqueness among continuous periodic
solutions) stays independent of the Strichartz construction: it uses only I2, I8, SF10–SF12 and
Lemma 4.1. The Fourier-law invariance (Proposition 9.1) comes before, and independently of, joint
continuity (Proposition 10.1), which uses it through Corollary 9.2.

### 15.3 Lean declarations

Names are in the namespace `InfiniteVolume.Periodic` unless they start with `InfiniteVolume.`;
files are in [`InfiniteVolume/Periodic/`](../../InfiniteVolume/Periodic/) unless stated.

| Result | Lean declarations | File |
|---|---|---|
| Theorem P | `InfiniteVolume.periodic_flow` | `Frozen/Main/PeriodicFlow.lean` |
| Lemma 1.1 (I1) | `gff_eq_map_gffReal`, `map_scaledCoeffVec_gff` | `FreeField.lean` |
| SF1, Lemma 2.1 (I2) | `coeff`, `continuous_coeff`, `continuous_proj`, `eq_of_coeff_eq` | `Fourier.lean` |
| Lemma 2.2 | `prop`, `norm_prop`, `prop_add_period` | `Sobolev.lean` |
| Lemma 2.3 | `sobolevNorm_sq_le_and_diffSeminormSq_le` | `DifferenceQuotient.lean` |
| Lemma 2.4 | `norm_synthB_le`, `norm_synthB_pow_four_le`, `norm_deriv_synthB_le` | `Bernstein.lean` |
| Lemmas 3.1–3.3 | `l4_strichartz`, `l8_block_estimate`, `l8_estimate` | `Strichartz.lean` |
| Definition 3.4, Lemma 3.4 (I3) | `IsYRep`, `yNorm`, `IsYRep.union`, `exists_isYRep_limit` | `SpaceY.lean` |
| Lemmas 3.5–3.6 | `exists_isYRep_prop`, `exists_isYRep_duhamel` | `Duhamel.lean` |
| Lemmas 4.1–4.3 | `norm_fderiv_nlsNonlin_le`, `norm_nlsNonlin_sub_le`, `norm_fderiv_nlsNonlin_sub_le`, `sobolevNorm_nlsNonlin_le`, `sobolevNorm_nlsNonlin_sub_le` | `NonlinearEstimates.lean` |
| Lemma 4.4 (I4) | `IsYRep.aestronglyMeasurable_nonlinH`, `lintegral_nonlinH_le`, `lintegral_nonlinH_sub_le`, `tendsto_lintegral_nonlinH_sub_proj` | `NonlinearY.lean` |
| Definition 5.1, Proposition 5.2, Lemmas 5.3–5.6 | `IsStrongSol`, `local_existence`, `IsStrongSol.recenter`, `IsStrongSol.eqOn`, `IsStrongSol.glue`, `IsStrongSol.coeff_eq` | `LocalTheory.lean` |
| Lemma 5.7 | `stability` | `Stability.lean` |
| Lemma 5.8 | `tendsto_yNorm_galSol` | `GalerkinConvergence.lean` |
| Lemma 6.1 (I5(a)–(d)) | `trace_fderiv_galField`, `galHam_galFlow`, `galFlow_spec`; `InfiniteVolume.odeFlow_spec`, `InfiniteVolume.det_fderiv_odeFlow` | `Galerkin.lean`; `ODE/` |
| Lemma 6.2 (I5(e)) | `map_galGibbs_galFlow`; `InfiniteVolume.map_withDensity_odeFlow` | `GalerkinGibbs.lean`; `ODE/FlowInvariance.lean` |
| Lemmas 7.1–7.2 | `gff_tail_sobolevNorm`, `gibbs_tail_sobolevNorm`, `gff_tail_blockProj`, `ae_tendstoUniformly_proj` | `Measures.lean` |
| Lemmas 7.3–7.4 | `truncGibbs_tendsto_gibbs`, `map_toGal_truncGibbs`, `map_galFlow_truncGibbs` | `TruncatedGibbs.lean` |
| Proposition 8.1 (I6), Corollary 8.2 | `deterministic_continuation`; `exists_goodSet`, `exists_globalDomain` | `Continuation.lean`; `Globalization.lean` |
| Proposition 9.1, Corollary 9.2 | `map_solCoeff_gibbs`, `gibbs_tail_solBlock` | `Invariance.lean` |
| Proposition 10.1 (I7), Lemma 10.2 | `InfiniteVolume.ae_tsum_iSup_blocks_lt_top`; `ae_mem_contSet`, `HasGlobalSol.exists_continuous_sum`, `HasGlobalSol.hasDerivAt_coeff` | `Probability/RandomBlocks.lean`; `JointContinuity.lean` |
| Proposition 10.3 (I8) | `isPeriodicNLSSolution_of_hasDerivAt_coeff`; `integral_mul_eq_integral_periodize` | `WeakSolution.lean`; `WeakFormulation.lean` |
| Theorem 11.1 | `periodic_uniqueness` | `Uniqueness.lean` |
| Lemmas 12.1, 12.2 | `eq_of_map_coeffVec_eq`, `measurable_of_hasSum_solBlock` | `Measurability.lean` |
