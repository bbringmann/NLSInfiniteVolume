*The stochastic heat (Langevin) equation for $`\beta=0`$ on $`\mathbb T_L`$: construction, Markov property, invariance of $`\mu_L`$, and the stochastic inputs of the coupling*, part 4 of 5. [← Part 3](stochastic-heat-langevin-3.md) · [Contents](stochastic-heat-langevin.md) · [Part 5 →](stochastic-heat-langevin-5.md)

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
q(t)=q_0+w(t)-\int_0^t\nabla U(q(s))\,\mathrm ds\qquad\text{for all }t\ge0,\qquad(7.1)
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
\mathrm{Re}\int_{-\pi L}^{\pi L}f\,\overline{\check b}\,\mathrm dx=\mathrm{Re}\sum_{n\in\mathcal I_N}\widehat f(n)\,\overline{b_n}=\langle c,b\rangle,\qquad|c|\le\|f\|_{L^2}\ \text{(Bessel)}.\qquad(8.1)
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
a_n(t)=a_{0,n}+\sqrt2\beta_n(t)-\int_0^t\big[\lambda_na_n(s)+\widehat{F(\psi_N(s))}(n)\big]\,\mathrm ds ;\qquad(8.2)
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

---

[← Part 3](stochastic-heat-langevin-3.md) · [Contents](stochastic-heat-langevin.md) · [Part 5 →](stochastic-heat-langevin-5.md)
