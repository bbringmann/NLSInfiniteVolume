*The stochastic heat (Langevin) equation for $`\beta=0`$ on $`\mathbb T_L`$: construction, Markov property, invariance of $`\mu_L`$, and the stochastic inputs of the coupling*, part 3 of 5. [← Part 2](stochastic-heat-langevin-2.md) · [Contents](stochastic-heat-langevin.md) · [Part 4 →](stochastic-heat-langevin-4.md)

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

---

[← Part 2](stochastic-heat-langevin-2.md) · [Contents](stochastic-heat-langevin.md) · [Part 4 →](stochastic-heat-langevin-4.md)
