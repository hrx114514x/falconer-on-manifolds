# A pointwise, synchronized mass criterion for pinned absolute continuity

Work in separated coordinate patches as in [pinned.md](pinned.md). The argument also allows [the directed metric conventions](../riem/oriented.md), and $f,g$ as in [regular-source.md](regular-source.md). All logs of masses are in bits. Suppose the source and pin probabilities are $\mu,\nu$. We state the criterion on a product admitting the following directional preparation, with $u,v>0$. For each sufficiently small $\sigma,\xi>0$, there are decreasing coarse relations $\Gamma_N$ on grid rectangles of depth at most $\xi N$, with intersection $\Gamma$ of mass arbitrarily close to one, and $G_N\subseteq\Gamma_N$ satisfying

```math
 (\mu\times\nu)(\Gamma_N\setminus G_N)\lesssim 2^{-cN}
```

for some $c>0$. The $G_N$ sections of source directions at each pin have cap bound $C2^{\sigma N}r^u$, and the corresponding sections of pin directions at each source have $C2^{\sigma N}r^v$ for $2^{-N}\le r\le1$. As shown in the preceding proofs, if the Frostman exponents are $s,t$, $s>d/2$ and $s+t>d$, then on countable products up to a null set one can take $u=v$ arbitrarily close from below to $\min(s,t,d-1)$, except on the smooth double-tangencies where the pinned conclusion already follows by classical estimates.

For $x,y$ write $m_j=-\log_2\mu(Q_j(x))$ and $n_j=-\log_2\nu(Q_j(y))$; here $Q_j$ are half-open dyadic cells, using a level zero cube containing both supports. Ignore null ancestry. Define

```math
 A_N=\max_{\lceil N/2\rceil\le a\le N}
       \left[m_N-m_a-(d-v)(N-a)\right].
```

Fix $J_0<\infty$ and $\varepsilon_*>0$. Use integer lists $0=a_0<\dots<a_J\le N$ of at most $J_0$ steps of nonincreasing lengths $l_j=a_{j+1}-a_j$ with $l_j+a_{j+1}\le(1-\varepsilon_*)N$. Include the empty list. Define

```math
 \begin{aligned}
 W(a,b)&=\min_{a\le h\le b}\left[n_h-n_a+u(b-h)\right],\\
 B_N&=m_N-dN+\max_{\text{lists}}\sum_{j<J} W(a_j,a_{j+1}).
 \end{aligned}
```

Only integer depths occur. $W$ is nonnegative, at most $u(b-a)$, and equals $u(b-a)$ when the pin profile grows at least at slope $u$ from this parent to every intermediate depth.

**Criterion.** Almost every pin gives absolutely continuous pinned images on the source sections where

```math
         \liminf_{N\to\infty} N^{-1}\max(A_N,B_N)>0.        \tag{15}
```

The list parameters can also be existential (one may take integers $J_0$ and positive rationals $\varepsilon_*$). That is, in any singular remainder both the late-source condition and every pinned list must fail at the same arbitrarily large scales, up to any fixed positive linear tolerance. The source and pin methods may alternate and the list may depend on both points. There is no packing-dimension assumption in (15).

## Proof

**Coarse profiles.** Restrict to pairs satisfying $\max(A_N,B_N)>4\alpha N$ eventually, with $\alpha>0$ fixed, and take $\xi,\sigma$ small enough depending on $\alpha,\varepsilon_*,J_0,d$. On sets of full measure up to a countable union of restrictions the sequences $m_j,n_j$ have linear upper bounds $C(1+j)$ and for all sufficiently large $i$ and all $j\ge i$

```math
 m_j-m_i\le d(j-i)+\sqrt j
```

and likewise for $n$. Indeed the anomalous-child estimate from [radial.md](radial.md) gives total probability $\le(j+1)2^{-\sqrt j}$ for a violation at depth $j$ with any ancestor. We use restrictions only as Borel multipliers; the profiles refer throughout to the original laws.

Take depths $\lfloor (1+\eta)^h\rfloor$ for small fixed $\eta>0$ and record the integer parts of the profiles there. Approximate any $m_i,n_i$ by the corresponding preceding mesh value. Uniformly on any fixed restrictions as above, at every $i\le N$ this costs at most $2d\eta N+o(N)$. Since there are at most $J_0$ summands, choose $\eta$ so that both $A_N,B_N$ computed from the coarse records change by $<\alpha N/4$ for large $N$. There are at most $\exp(O(\log^2 N))=R^{o(1)}$ joint records up to depth $N$, $R=2^N$. This one record at $N$ determines also each approximate criterion at every smaller tested resolution.

For fixed large $N_0$ let $H_N$ be the relation consisting of pairs in these restrictions and in $\Gamma_N$ on which the approximate maximum exceeds $3\alpha M$ for all $N_0\le M\le N$. These are **decreasing** finite unions of rectangles. They cover in the limit the pairs of interest in $\Gamma$ by varying $N_0$ and the countable restrictions. At the new scale, in each product of record classes choose one of the two winning tests and a witnessing depth or list. Below we bound the dyadic bandpass of the pinned images of $H_N$, in averaged $L^1$, by a summable sequence. Only the removal of $\Gamma_N\setminus G_N$ is charged within a scale, without any assumption on the rate at which $H_N$ approaches its limit.

**Source test.** Suppose the first test wins and let $\hat m_i$ denote the common approximate values. One has $\hat m_N-\hat m_a-(d-v)(N-a)>3\alpha N$. Thus $N-a\gtrsim\alpha N/d$ by the increment bound and the chosen mesh precision. Take $l=2^{-a}$ and $H=Rl$. In this product of record classes write $\mu',\nu'$ for the original laws restricted to the classes. Use the same proof as (14) of [regular-source.md](regular-source.md), interchanging the names of the angular exponents there and here. Use the conditional source $\mu'|_Q/\mu'(Q)$ and keep pins with at least half of that conditional measure admitted to $G_N$. The coarse filter is constant on each source $Q$ for a fixed pin. At this general $a$, $Rl^2\le1$ still holds. The frequency calculation gives

```math
 \int_{\Omega_Q}\|\psi_R*\lambda_{y,Q}\|_1\,d\nu'(y)
 \lesssim \left(R^\sigma H^{d-v}
       \frac{2^{-\hat m_N+2d\eta N+o(N)}}{\mu'(Q)}\right)^{1/2}
       +O_M(H^{-M}) .
```

In fact the integrated decaying kernel on the source product in the angular-volume step needs only the maximum level-$N$ mass, divided by the conditional denominator. Sum over shells of width $2^{-N}$ using the polynomial number of such cubes per enlarged ball. This remains true with a rough subunit source shift. For any level-$a$ cube meeting the source class, the original mass is at least $2^{-\hat m_a-2d\eta N-o(N)}$, so there are at most $2^{\hat m_a+2d\eta N+o(N)}$ relevant cubes. Summation with weights $\mu'(Q)$ and Cauchy–Schwarz now costs at most

```math
 C\left( R^{\sigma+4d\eta+o(1)}\,2^{(d-v)(N-a)+\hat m_a-\hat m_N}\right)^{1/2}
       +O_M(H^{-M}).
```

This is power-small. The cost of excluded pins with the half-mass test, integrated against the restricted sources and summed over these disjoint record products, is at most twice the deleted directional mass at this scale.

**Pin test.** Suppose the second test wins. Use the weighted graph estimate (9) of [pinned.md](pinned.md) with this list, on $\nu'$ and with $R=2^N$. Discard pin parents where $\nu'(Q)<R^{-\sigma}\nu(Q)$ at a selected depth; this loses at most $J_0R^{-\sigma}$. Thereafter a parent at depth $a$ has mass at least $2^{-\hat n_a-(\sigma+2d\eta)N-o(N)}$ under $\nu'$. When the centre of a depth-$b$ child is used for the angular test, each annulus at distance $\asymp 2^{-h}$, $a\le h\le b$, meets a bounded number of depth-$h$ pin cells of restricted mass at most $2^{-\hat n_h+2d\eta N+o(N)}$. Therefore the angular average of the tested tube mass divided by the parent mass is bounded by

```math
 R^{(5d+2)\sigma+4d\eta+o(1)} 2^{-\widehat W(a,b)}
```

by the same two-cap consequence of the eikonal as in (7). Markov permits cutoff thresholds $L_j=R^{(5d+4)\sigma+4d\eta}2^{-\widehat W(a_j,a_{j+1})}$ with power-small deletion. If $l_j$ is bounded or small compared with $\sigma N$ the bound may simply be trivial. The integration by parts proof of (9) only uses the nonincreasing lengths and their prescribed positive slack from $N-a_{j+1}$. The same slack controls the inverse stationary phase error. The estimate (11) for the source is now $O(R\,2^{-\hat m_N+2d\eta N+o(N)})$ by the level-$N$ mass bound, as in the preceding paragraph. With the source shift the phase becomes $\phi(x,w)+f(x)$ up to the choice of orientation; the same kernel estimate follows from uniform lower bounds on the joint frequency gradient as in §1 of [rough.md](../riem/rough.md). The pin shift has unit modulus at fixed frequency and is irrelevant.

After summing the coarse products for $\Gamma_N$ and squaring, the resulting integrated squared shell bound is at most

```math
 R^{d+4d\xi+O_d((J_0+1)(\eta+\sigma))+o(1)}
       2^{-\hat m_N-\sum_j\widehat W(a_j,a_{j+1})}.
```

Choose $\xi,\eta,\sigma$ small enough that the excess above $d$ is $<\alpha$ for large $N$. This is again power-small; as before this gives a power-small $L^1$ bound on the bandpassed measure by Plancherel on a bounded interval and rapid tails. For an unbounded Borel pin shift translate this interval by the pin shift; the unshifted measures have bounded supports. All power-small errors remain summable after the subpower number of record products. Estimates of the two types need not have equal exponents.

**Monotone passage.** Write $\lambda_{y,N}$ for the positive restricted pinned measures from $H_N$ and $\lambda_{y,\infty}$ for their decreasing limits. Let $P_N$ be a smooth approximate identity with compact Fourier support, equal to one in frequency on a fixed neighbourhood of the origin scaled by $2^N$. Then

```math
 \|P_N*\lambda_{y,N}-P_{N-1}*\lambda_{y,N-1}\|_1
 \le \|(P_N-P_{N-1})*\lambda_{y,N}\|_1
  +C(\lambda_{y,N-1}-\lambda_{y,N})(\mathbb R).
```

The first term is summable in the pin average by the preceding estimates for the bandpass, and the second telescopes by positivity. Hence the functions converge in $L^1(\nu\times dt)$ to a density for $\lambda_{y,\infty}$, by weak convergence. Varying the starting cutoff of $\Gamma_N$ gives limiting relations of masses tending to one. Countably many restrictions and rational margins now yield (15).
