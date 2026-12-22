*The periodic flow for real $`p\in[3,5]`$: a Strichartz-route proof*, part 2 of 3. [← Part 1](periodic-flow-strichartz-1.md) · [Contents](periodic-flow-strichartz.md) · [Part 3 →](periodic-flow-strichartz-3.md)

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
u(t)=S(t-t_0)\psi-i\int_{t_0}^tS(t-s)\,QF(\tilde u(s))\,\mathrm ds,\qquad(\mathrm{D})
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
C_1C_N|I|^\theta(4C_1K)^{p-1}\le\tfrac12.\qquad(\star)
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
\big(2T\max\{1,c_0^{-1}K^\gamma\}+3\big)\cdot2\mathcal Z_L^{-1}C_G\,e^{-K^2/4}\le\varepsilon\qquad(8.1)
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

---

[← Part 1](periodic-flow-strichartz-1.md) · [Contents](periodic-flow-strichartz.md) · [Part 3 →](periodic-flow-strichartz-3.md)
