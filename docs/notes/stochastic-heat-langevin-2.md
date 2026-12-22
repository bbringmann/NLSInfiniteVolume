*The stochastic heat (Langevin) equation for $`\beta=0`$ on $`\mathbb T_L`$: construction, Markov property, invariance of $`\mu_L`$, and the stochastic inputs of the coupling*, part 2 of 5. [← Part 1](stochastic-heat-langevin-1.md) · [Contents](stochastic-heat-langevin.md) · [Part 3 →](stochastic-heat-langevin-3.md)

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
\partial_tv=\partial_x^2v-v-F(v+z),\qquad v(0)=\varphi,\qquad(4.1)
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
\Psi_M(\varphi,z)(s+\cdot)=\Psi_M\big(\Psi_M(\varphi,z)(s),\,z^{(s)}\big),\qquad z^{(s)}(t):=z(s+t)-S(t)z(s),\qquad(4.2)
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

---

[← Part 1](stochastic-heat-langevin-1.md) · [Contents](stochastic-heat-langevin.md) · [Part 3 →](stochastic-heat-langevin-3.md)
