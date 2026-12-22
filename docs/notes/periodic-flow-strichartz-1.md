*The periodic flow for real $`p\in[3,5]`$: a Strichartz-route proof*, part 1 of 3. [Contents](periodic-flow-strichartz.md) · [Part 2 →](periodic-flow-strichartz-2.md)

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

---

[Contents](periodic-flow-strichartz.md) · [Part 2 →](periodic-flow-strichartz-2.md)
