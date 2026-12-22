*The periodic flow for real $`p\in[3,5]`$: a Strichartz-route proof*, part 3 of 3. [← Part 2](periodic-flow-strichartz-2.md) · [Contents](periodic-flow-strichartz.md)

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
\int_{\mathbb R}\int_0^{2\pi L}w\,(-i\partial_t\psi^{\rm per}+\partial_x^2\psi^{\rm per})\,\mathrm dx\,\mathrm dt=\int_{\mathbb R}\int_0^{2\pi L}F(w)\,\psi^{\rm per}\,\mathrm dx\,\mathrm dt.\qquad(10.1)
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

---

[← Part 2](periodic-flow-strichartz-2.md) · [Contents](periodic-flow-strichartz.md)
