# Pinned maximal Fourier decay in dimension three

This note uses [maximal.md](../riem/maximal.md), the angle-history argument of [planar-max.md](../geo_eikonal/planar-max.md), the new [line-energy estimate](line-energy.md) and [Bright–Ren–Wang, *Sharp Higher Dimensional Radial and Bourgain-type Projection Estimates*, 18 December 2026, Theorem 15](https://arxiv.org/pdf/2612.31315#page=7). Measures on separated compact patches in a small three-dimensional metric chart are denoted by $\mu$ (source) and $\nu$ (pin). Geodesic distances are as in those notes, including smooth off-zero strongly convex reversible or directed Finsler metrics.

For $s,t>3/2$ Frostman exponents, put $1<u<\min\{s,t,2\}$. Suppose

```math
                  s+\frac{3}{5-u}t>3.                                  \tag{1}
```

Then on prepared products with the two angular bounds of [maximal.md](../riem/maximal.md) at exponent $u$, we have its estimate (2):

```math
 \left|\iint e^{iR h(y)D(x,y)}a(x)b(y)\,d\mu(x)d\nu(y)\right|
 \lesssim R^{-\gamma}+(\mu\times\nu)(G^c),
```

for some $\gamma>0$, uniformly for measurable $1\le h\le 2$ and bounded separate weights of modulus at most one. The same conclusions as §5 of that note follow. For equal dimensions this gives a pin of positive Fourier dimension in every local compact source of dimension

```math
                  >(11-\sqrt{61})/2=1.594875\ldots .
```

This estimate gives positive Fourier dimension, not positive length. For existence take $s=t$ slightly below the set dimension and $u$ just below $\min(s,2)$. In the displayed range the condition with $u=s$ is $s^2-11s+15<0$. Larger exponents can always be decreased. All-product preparation away from charged surfaces is not needed: in the diffuse case use the coarse cell filtration at sufficiently small grid exponent and a fixed positive limit relation as in [maximal.md, §5](../riem/maximal.md). Its construction works for any noninteger $u<\min(s,t,2)$ by [radial.md](radial.md). For a mixed smooth patch and transverse rays the full product works on smaller products by [pinned.md, §5](pinned.md). On double tangencies the direct frequency-integrated estimate there suffices.

### Local linear estimate

Use the profiles $m,M$ and the normalized variables and limiting argument of [maximal.md, §§1–4](../riem/maximal.md). Write $A(c)=m'(1-c)$, $H(c)=M(c,c)$, $H'=b+\ell$ at almost every $c$ with the slope convention of that proof. Large correlation forces

```math
 A+\ell+B(b)\le3,\qquad B(A)+B(b)\le2,\qquad
 B(p)=\min\{p,(p+u)/2,2\}.                                               \tag{2}
```

The change is that the linear projection exponent can be replaced by $B(p)$, as follows.

Fix $p>0$, $0<\omega<B(p)$. At scale $\delta$ a point probability with $p$-ball loss $\delta^{-\epsilon}$ has a Borel set of bad directions outside which no $\delta^{-B(p)+\omega}$ tubes of width $C\delta$ in that direction cover point mass $\delta^{c_*}$; the bad set has mass $\le\delta^{c_*}$ for every angular subprobability with $u$-cap loss $\delta^{-\epsilon}$, for suitable $\epsilon,c_*>0$. Otherwise take a sequence with the two losses and the two small-mass thresholds subpower. Restrict and normalize to bad directions, choosing covering lists by rounding spatial anchors as in [radial.md](radial.md). Sample $\lceil\delta^{-u}\rceil$ directions and $\lceil\delta^{-p}\rceil$ points independently. The same binomial tail argument as in that note gives subpower cap and ball losses on all scales, with subpower multiplicities in $\delta$-balls. With probability tending to one every sampled direction covers a subpower proportion of the sampled points, by the lower binomial tail and union bound (the point sample size is a fixed power). Thus these samples satisfy the set hypotheses of Bright–Ren–Wang Theorem 15 with subpower losses: $u>1$ supplies hyperplane nonconcentration by their Remark 16. Their exponent $\beta_3(p,u)$ is exactly $B(p)$ by formula (5). Taking their output error $\omega/2$ gives a contradiction. The case $p=0$ just uses the trivial bound.

Use this estimate in place of the initial tube-mass calculation in §3 of maximal.md. At each selected conditional law and scale $K^{-1}$, use the common bad set for that law with $\omega$ small compared with the strict excess assumed for a contradiction to (2). All regularity losses at this scale can be made smaller than $\epsilon$. Apply the bad-set estimate against the opposite angular law at each actual witness. On each surviving rectangle or frequency bin, projected tubes at the centre direction are included in tubes of slightly enlarged width at any one of its retained witness directions, since the angular perturbation is $o(K^{-1})$. For that centre projection discard points in projected cells of mass greater than $K^{-B(p)+2\omega}$ and their fixed neighbours. There are $O(K^{B(p)-2\omega})$ such cells, so this costs a power by robustness. Test membership using only the centre and the projected cell of the point, giving separate factors on each rectangle, as in the middle interval of [radial.md](radial.md). After this the projected ball bound at scale $C/K$ is $O(K^{-B(p)+2\omega})$. The smallness parameters in the frequency conditioning and the light parents can be chosen after $\omega$ so their losses do not affect either strict inequality. The two bilinear estimates of maximal.md prove (2). If only the first test is used, apply the argument just on the spatial pin law conditioned on each frequency bin and sum the $O(1)$ relevant bins for a ball in the full-rank image.

### The history constraint

We claim that at each interior $c$ where $A(c)$ exists and is positive,

```math
 H(c)\le M(j,c)+(4-u)(c-j) \qquad(\max(0,2c-1)\le j\le c).               \tag{3}
```

Suppose there is a strict violation. Choose $p>4-u$ sufficiently near $4-u$ and move the violating $j_0$ a little into the allowed interval so violation persists with coefficient $p$. Minimize $M(z,c)-pz$ on $[j_0,c]$ at $j<c$. The pin law in joint cells of depths $(j,c)$ now has ball exponent $p$ on the whole relative interval to scale $D_0=R^{-(c-j)}$, up to the light-parent and subpower losses. More precisely for a small $h<\min(c-j,c/2,1-c,j)$ let $K=R^h$, $a=1-c$. On retaining joint cells $P$ of probability at least $R^{-M(j,c)}K^{-\epsilon}$, the spatial marginal in the cell scaled by $l^{-1}=R^j$ obeys the $p$ bound with loss $K^{\epsilon+o(1)}$, by the joint upper bounds and the minimum property. The discarded mass is $O(K^{-\epsilon+o(1)})$. At $x$-cells $Q$ of depth $a$ likewise discard light parents and take the local $A(c)$-ball bound to relative scale $K^{-1}$ with loss $K^{O(\epsilon)}$, choosing $h$ small enough after $\epsilon$. Require also $h<c-j$ as above.

Apply [line-energy.md, (1)](line-energy.md) at $\delta=D_0$ to each conditional pin label law $\eta_P$, and to the **full** selected class of $x$ on $G$. Here $p+u>4$. This bounds by $D_0^2 K^{O(\epsilon)+o(1)}$ the average on $G$ of the mass under $\eta_P$ of other pins with direction within $C R^{-c}$ of the witness direction. The same upper estimate holds when both directions are seen from the centre of $Q$ instead. In fact the change in their difference is $O(R^{-a-j})=o(R^{-c})$ by the mixed derivative bound. Discard cases exceeding $D_0^2 K^{C'\epsilon}$ at that centre, losing a power in total by Markov's inequality. This is a pin-side restriction within each rectangle.

For completeness the remaining binning is as in [planar-max.md, §2](../geo_eikonal/planar-max.md) with two angular coordinates. The pin directions in $P$ from $x_Q$ are covered by $O(R^{2(c-h-j)})$ bins of width $R^{-c+h}$. Omit bins of mass below $R^{-2(c-h-j)}K^{-\epsilon}$, paying $O(K^{-\epsilon})$. Normalize the remaining bins by the full pre-cutoff mass. The rescaled direction variable $T=R^{c-h}(\theta_{x_Q}(y)-\theta_0)$ now has mass $O(K^{-2+O(\epsilon)})$ on every ball of radius $C/K$ on the retained part, by the preceding estimate. Here $\theta$ are smooth coordinates for the direction parameter on the unit sphere and $\theta_0$ is the bin centre. With $X=R^a(x-x_Q)$, projection onto the two components $p'_{x_Q}(\theta_0)^T X$ has a ball exponent $\min(A(c),u)>0$ down to $C/K$ after the elementary tube discard of maximal.md §3. Here $p_{x_Q}(\theta)$ is the signed distance covector, and the kernel of this projection is the ray tangent. For this one averages over the full opposite pin law on the good pairs. The actual direction changes by $O(R^{-a}+R^{-c+h})=o(K^{-1})$. Thus the cutoff may again be made separately in each product bin.

Subtract the phase at $x_Q$ and the $x$ increments at a single representative pin and frequency in the parent. Up to terms depending on only one side, the phase is

```math
 K\rho_0\, T\cdot p'_{x_Q}(\theta_0)^T X
 + R^c(\rho-\rho_0)p_{x_Q}(\theta_0)\cdot X
 + O(R^{-c+2h}+R^{1-2a-j}).
```

Indeed the Hessian difference in $x$ across the joint pin cell is $O(R^{-j})$, and the angular expansion has quadratic error $O(R^{-c+2h})$. Both errors are power-small, and $R^c(\rho-\rho_0)$ stays bounded. Expand the exponential of the second term in an absolutely summable series of bounded separate functions. The two-dimensional bilinear estimate of maximal.md §4 on the first term now has a power gain since the exponents sum to more than two. All costs are powers on $G$ and are summed with the full conditional and parent weights. As in that proof the complement of $G$ can be charged once outside the retained rectangles. This proves (3).

### Integrated estimate

Set $C_*=(5-u)/3>1$. On $A>0$, (2) implies

```math
 H'\le C_*(3-A).
```

For $A>u$, the second inequality forces $b<u$ since $2u>2$, and then the first gives $H'\le3-A$. The same applies when $A\le u$ and $b\le u$. In the remaining case $0<A\le u<b$, the second inequality requires $B(b)<2$ and $A+(b+u)/2\le2$, so $H'\le b+1\le 5-u-2A\le C_*(3-A)$.

Take the closure $S$ of the differentiability points in (3), adjoining zero. It contains $1$ since $\int_c^1 A\ge s(1-c)$ for all $c$ by the Frostman condition. By continuity (3) holds on $S$, and hence $H'\le 5-u$ almost everywhere there, using $M(j,c)\le H(j)+c-j$ at $j=c-h$. This covers $A=0$ on $S$. On a complementary gap $(a,b)$ one has $A=0$ a.e., hence $s(1-a)\le3(1-b)$ and $s>3/2$ gives $2b-1\le a$. If $b=1$ the gap is impossible. Apply (3) at $b$ with $j=a$ to get $H(b)-H(a)\le(5-u)(b-a)$. Summing all gaps and integrating on the closed set proves $t\le H(1)\le C_*(3-m(1))$, contradicting (1).
