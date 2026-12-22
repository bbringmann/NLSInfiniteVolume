*The stochastic heat (Langevin) equation for $`\beta=0`$ on $`\mathbb T_L`$: construction, Markov property, invariance of $`\mu_L`$, and the stochastic inputs of the coupling*, part 5 of 5. [← Part 4](stochastic-heat-langevin-4.md) · [Contents](stochastic-heat-langevin.md)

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
\mathbb E_{\bar{\mathbb P}}\big[\varsigma_L(\Phi)f(\widehat{\psi(t)}_J)\big]=\mathbb E_{\bar{\mathbb P}}\big[\varsigma_L(\Phi)f(\widehat\Phi_J)\big]\ \Big(=\int f(\widehat{\varphi_0}_J)\,\mu_L(\mathrm d\varphi_0)\Big).\qquad(9.1)
```
*Step 3 (Galerkin identity).* For dyadic $`N`$ with $`J\subseteq\mathcal I_N`$, Corollary S8.7 with $`\upsilon(a):=f((a_n)_{n\in J})`$
(note $`\widehat{\psi_N(t)}(n)=a_n(t)`$ and $`\widehat\Phi(n)=a_{0,n}`$ for $`n\in\mathcal I_N`$; the $`a`$, $`\psi_N`$ of the setting are those of
Corollary S8.7) gives
```math
\mathbb E_{\bar{\mathbb P}}\big[\varsigma_N(\Phi)f(\widehat{\psi_N(t)}_J)\big]=\mathbb E_{\bar{\mathbb P}}\big[\varsigma_N(\Phi)f(\widehat\Phi_J)\big].\qquad(9.2)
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

---

[← Part 4](stochastic-heat-langevin-4.md) · [Contents](stochastic-heat-langevin.md)
