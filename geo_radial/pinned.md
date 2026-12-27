# Almost-everywhere pinned distances with regular pins in variable metrics

Write $D$ for the distance of a smooth Riemannian or smooth off-zero reversible strongly convex Finsler metric on a $d$-manifold, $d\ge2$. Work in a sufficiently small coordinate ball as in [the eikonal construction](../geo_eikonal/geodesic.md). All dimensions refer to the original metric or equivalently local Euclidean coordinates. Measures are finite and the two-sided $s,t$ ball bounds are ordinary Frostman upper bounds. This proof uses [the directional bootstrap](radial.md), [curved plate removal](../riem/plates.md), and §§1 and 3 of [the eikonal calculation](../geo_eikonal/geodesic.md), including the Finsler extension. The argument uses [Bochen Liu's multiscale weighted extension idea](https://arxiv.org/abs/2603.15328), whose Theorem 1.1 treats regular pins in the Euclidean plane. The proof below works directly with geodesic phase integrals and does not require a spherical-mean identity.

**Claim.** Suppose $\mu$ is $s$-Frostman, $\nu$ is $t$-Frostman,

```math
 s>d/2,\qquad s+t>d.
```

There is an $\epsilon_0(d,s,t)>0$ such that if $\nu$ is carried by countably many sets of upper box dimension $<t+\epsilon_0$, then for $\nu$-almost every $y$ the pinned measure $(x\mapsto D(x,y))_\#\mu$ is absolutely continuous. In fact on a countable decomposition of the pair space up to a null set the corresponding restricted pinned measures have densities locally in $L^{1+\delta}$ for almost all pins, for some $\delta>0$ per piece.

In particular, if local Borel sets $E,F$ satisfy $\dim_H E>d/2$, $\dim_H E+\dim_H F>d$, and $\dim_P F=\dim_H F$, then

```math
 \mathcal L^1\{D(x,y):x\in E\}>0
```

for all $y\in F$ outside a subset of Hausdorff dimension strictly smaller than $\dim_H F$. For this assertion one can first use a compact positive-dimensional source subset carrying a Frostman probability at some $s<\dim_H E$ still satisfying the strict hypotheses. Choose $t<\dim_H F$ sufficiently close to it; the quantitative conditions in the proof allow $\epsilon_0$ bounded away from zero for these $t$. The packing-dimension hypothesis implies the countable cover condition by the modified upper box characterization of packing dimension. The set of pins at which the compact source has zero length is Borel, since its distance images vary continuously in Hausdorff metric and the measure of compact sets is upper semicontinuous. A bad subset of dimension $>t$ would carry a $t$-Frostman measure, a contradiction. In the single-set application choose a small coordinate ball where a subset still has dimension above threshold; for the assertion on all but an exceptional set of smaller dimension the two sets must be in the same local ball as stated.

## 1. Reductions

Restrict to separated compact patches supporting probability measures; regularity of finite Borel measures, countably many local covers and the zero mass of the diagonal justify this reduction. Also restrict the pin measure to one set with upper box dimension $<t+\epsilon_0$ at a time, using compact subsets of its closure. Constants below may depend on the patches and measures. Choose a noninteger

```math
 d-s<u<\min(s,t,d-1), \qquad g=s+u-d>0,\quad k=\lceil u\rceil\le d-1 .
```

We first treat pairs for which the following preparation holds for any small $\sigma,\xi>0$. For every large $R=2^N$ there is a relation $\Gamma_N$ constant on rectangles of partitions of the two coordinates into at most $R^\xi$ parts on each side. It approximates a fixed relation $\Gamma$ in product measure to $O(R^{-c})$, $c>0$. On a subrelation $G_N$ losing $O(R^{-c})$ more, for each pin $y$ the direction distribution of sources on its section is bounded on caps of radius $R^{-1}\le r\le1$ by $C R^\sigma r^u$. Here the direction can be measured by the common parameter $w(x,y)$ of the oriented ray from $y$ to $x$, since at fixed $y$ this is a uniformly bi-Lipschitz change of angular variable. We seek the conclusion on $\Gamma$ with the restricted original, unnormalized measures. The exponent $c$ can be arbitrarily small depending on the fixed choices.

If neither measure charges any smooth $k$-patch, the preparation holds with limiting mass arbitrarily close to one. Indeed, reduce their common ball exponent to any $s_0\in(u,\min(k,s,t))$. Use curved plate removal at dimension $k$, and then (2) of [radial.md](radial.md) at $\tau=u$. The sole possible integer in $[s_0-1,u)$ is $k-1$. For $k=1$ use the positive initial cap exponent given directly by plate removal as in [inverse.md](inverse.md). The coarse grid parameter may be arbitrarily small after $\sigma,\xi$ have been fixed, hence its cell count is permitted. If both $s,t>k$, alternatively start with $s_0$ just above $k$ and below $u+1$, requiring no plates. We explain the general smooth-patch reduction in §5.

## 2. Angular cutoffs on the pin side

Let $n=d-1$. Use the eikonal $\phi(y,w)$ and $B_w(y)=\partial_w\phi(y,w)$ from [the companion proof](../geo_eikonal/geodesic.md), with the same compact coordinate conventions. For fixed distinct $y,y'$ the condition $|B_w(y)-B_w(y')|\le h$ puts $w$ in two caps of radius $C h/|y-y'|$. The difference of these $B$-coordinates has derivatives in $w$ of each fixed order $O(|y-y'|)$. We use these two facts also at nearby pin cells.

Choose a fixed integer $J$ with $u(2/3)^J<g/8$. Use nested half-open dyadic pin cells of depths

```math
 a_0=0,\quad a_j=\lfloor N(1-(2/3)^j)\rfloor,\quad
 l_j=a_{j+1}-a_j\quad(0\le j<J).
```

After fixed scaling take a single level zero cell. Thus $N-a_{j+1}-l_j\ge c_J N$, the lengths decrease for large $N$, and $l_0\le N/3$. Fix $\epsilon_0,\sigma,\xi>0$ sufficiently small that

```math
  J(2\epsilon_0+20d\sigma)+4\xi<g/4,
  \qquad 20\sigma<c_J.
 \tag{6}
```

A cell $Q$ at any of these depths $a$ is light if $\nu(Q)<2^{-ta}R^{-2\epsilon_0}$. The union of light cells at any chosen depth has mass $O(R^{-\epsilon_0})$, by the box assumption. Remove pins in any of these light cells for this shell only. Write $Y_R$ for the other pins. All cell mass estimates use the full $\nu$.

Let $Q$ be a nonlight depth-$a_j$ parent, $P\subset Q$ a depth-$a_{j+1}$ child, and $z_P$ its centre. Set $h_j=R^{5\sigma}2^{-a_{j+1}}$ and $L_j=2^{-u l_j}R^{2\epsilon_0+20d\sigma}$. For each actual $y\in P$, estimate the angular average under the section of $G_N$ of the function

```math
 w\longmapsto \nu\{y'\in Q: |B_w(z_P)-B_w(y')|\le 10 h_j\}.
```

On $|z_P-y'|\asymp 2^{-a}$, $a_j-O(1)\le a\le a_{j+1}$, the two-cap bound makes the average at most $C R^{(1+5u)\sigma}2^{-u(a_{j+1}-a)}$ times the annular mass $O(2^{-ta})$. For points closer than $2^{-a_{j+1}}$, use their total mass. As $t>u$, the sum is at most $C R^{(1+5u)\sigma}2^{-u l_j}2^{-ta_j}$. Dividing by $\nu(Q)$ and applying Markov, directions where this function exceeds $L_j\nu(Q)$ cost $O(R^{-\sigma})$ of the source measure for each retained pin on $G_N$.

Choose a smooth spherical cutoff $b_{j,P}$ between zero and one, equal to one on the good directions just obtained, supported where

```math
 \nu\{y'\in Q: |B_w(z_P)-B_w(y')|\le 4h_j\}\le L_j\nu(Q),
 \tag{7}
```

with derivative bounds $C_m 2^{m l_j}$. Indeed changing the angle by $O(2^{-l_j})$ varies the difference by $O(2^{-a_{j+1}})$, much less than the width buffer; thicken the good set and smooth at that scale in fixed charts. Arbitrary fixed-order normalized derivatives have the same support and bounded amplitude and derivative bounds, after dividing the order-$m$ derivative by $2^{m l_j}$. Set $b(y,w)=\prod_j b_{j,P_{j+1}(y)}(w)$ on $Y_R$. The replacement of $1_\Gamma(x,y)$ by

```math
 1_{\Gamma_N}(x,y)1_{Y_R}(y)b(y,w(x,y))
 \tag{8}
```

has $L^1(\mu\times\nu)$ error $O(R^{-c'})$ for some $c'>0$. This uses the cap law only on $G_N$ and the full original masses elsewhere.


## 3. A weighted extension estimate for the retained pins

For $r\in[R/2,2R]$ the operator

```math
 {\cal E}f(y)=1_{Y_R}(y)\int e^{-ir\phi(y,w)} b(y,w) f(w)\,dw
```

satisfies

```math
 \|{\cal E}f\|_{L^2(\nu)}^2
 \lesssim \left(\prod_{j=0}^{J-1}L_j\right)\|f\|_2^2 .
 \tag{9}
```

One may replace each cutoff by one of its fixed-order normalized derivatives from §2. An arbitrary bounded pin multiplier is harmless.

For a depth-$a_j$ parent $Q$, use the dual integral $U_Q(w)$ of $e^{ir\phi(y,w)}h(y)$ over $Y_R\cap Q$ against $\nu$, including the product of factors with indices $\ge j$. We claim

```math
 \int |U_Q(w)|^2\,dw
 \lesssim \nu(Q)\|h\|_{L^2(\nu|_Q)}^2\prod_{i\ge j}L_i.
```

This is Cauchy–Schwarz at $j=J$. For the induction, decompose into child integrals $b_{j,P}U_P$. Insert a smooth nonnegative angular partition of bounded overlap into caps of radius $O(2^{-l_j})$, with derivatives of order $m$ bounded by $C_m2^{m l_j}$. For each cap of centre $\omega$ expand the square. Keep only children with cutoff support meeting the cap, and pairs with

```math
 |B_\omega(z_P)-B_\omega(z_{P'})|\le 2h_j .
```

For a deleted pair, for every $y\in P,y'\in P'$ the angular phase gradient has size $\gtrsim R h_j$ on that cap, since changing angles and centres costs $O(2^{-a_{j+1}})$ before multiplication by $r$. The phase derivatives of higher order are $O_m(R 2^{-a_j})$. The derivatives on the remaining product of cutoffs respect the current derivative scale because the later $l_i$ decrease. By repeated angular integration by parts the deleted contribution, summed over all caps and pairs, is $O_M(R^{-M})\nu(Q)\|h\|_{L^2(\nu|_Q)}^2$ for every fixed $M$. Indeed the cost per integration is bounded by a constant times

```math
 \frac{1+2^{l_j}+2^{-a_j}/h_j}{R h_j}\lesssim R^{-c_J}
```

and there are only polynomially many caps. One can fix a gradient component in the coordinate frame at the centre, since the variation is $o(R h_j)$.

In a retained row $P$, take a witnessing angle of its factor in the cap. Every neighbouring $P'$ lies wholly inside the set in (7) for that angle, since the same perturbation estimate applies. Thus $\sum_{P'}\nu(P')\le L_j\nu(Q)$, and similarly for columns. For children of positive mass use

```math
 2|U_P U_{P'}|\le
 \frac{\nu(P')}{\nu(P)}|U_P|^2+
 \frac{\nu(P)}{\nu(P')}|U_{P'}|^2 .
```

Remove the bounded current factors, sum the cap partition to one, and apply the child bounds multiplied by $O(L_j\nu(Q)/\nu(P))$. The child norms squared add. The negligible errors are absorbed as the products of the $L_i$ are bounded below by $R^{-u}$. This proves the claim and (9).

## 4. From (9) to pinned densities

Let $\lambda_y$ be the image of $1_\Gamma(x,y)d\mu(x)$ under $x\mapsto D(x,y)$ and let $\lambda_{y,R}$ use (8). We have

```math
 \int \|\lambda_y-\lambda_{y,R}\|_{\rm TV}\,d\nu(y)\lesssim R^{-c'}.
```

Write $1_{\Gamma_N}$ as a sum of at most $R^{2\xi}$ bounded products of a source function and a pin function. Work on patches small enough for a single angular chart near the positive stationary point. The parameter-dependent inverse stationary-phase expansion of [geodesic.md, §3](../geo_eikonal/geodesic.md) expresses $\widehat\lambda_{y,R}(r)$, up to $O_M(R^{-M})$, as a sum of terms

```math
 r^{n/2} {\cal E}\!\left[c(w)\int e^{ir\phi(x,w)} a(x)\,d\mu(x)\right](y),
 \tag{10}
```

with uniformly bounded spatial factors, bounded $c$, permitted normalized derivatives in $\mathcal E$, and total coefficient bound $O(R^{2\xi})$. A bounded multiplier in $y$ or bounded scalar depending on $r$ is harmless. To clarify the normalization, the inverse formula there may be multiplied by $D^{n/2}$ to remove the weight; on separated patches this is smooth. Its order-$m$ correction involves at most $2m$ angular derivatives, giving the factor $r^{-m}2^{2m l_0}=O(R^{-m/3})$. The fixed order chosen after $M$ and all products at this order are allowed in (9). All remaining smooth factors of $x,y,w$ have absolutely summable separated expansions in the two space variables by Fourier series, with uniform angular bounds; the rough multipliers are never differentiated in space.

For bounded $a$, let $F(r,w)$ denote the inner integral in (10). Then

```math
 \int_{R/2}^{2R}\int |F(r,w)|^2\,dw\,dr \lesssim R^{1-s}.
 \tag{11}
```

Indeed use a smooth enlarged radial majorant and integrate the kernel in $r/R,w$. The phase gradient in those variables is bounded below by $cR|x-x'|$, by the bi-Lipschitz property of $(\phi,B)$, with higher derivatives $O_m(R|x-x'|)$. Integration by parts gives the bound $C_M R(1+R|x-x'|)^{-M}$; apply the $s$-ball bound.

The triangle inequality, (9) and (11) imply

```math
 \int\int_{R/2}^{2R}|\widehat\lambda_{y,R}(r)|^2\,dr\,d\nu(y)
 \lesssim R^{d-s+4\xi}\,2^{-u a_J} R^{J(2\epsilon_0+20d\sigma)}
 \lesssim R^{-g/2}
```

by (6). Negative frequencies follow by conjugation. For a smooth dyadic bandpass on the line, Young's inequality bounds the integrated $L^1$ error using the TV estimate. On a fixed bounded output interval, apply Cauchy–Schwarz and Plancherel to the approximation. Off an enlargement of the common compact support use the rapid kernel decay on the original measures. It follows that for some $\gamma>0$ the $L^1(d\nu(y)\,dt)$ norm of each bandpass piece of $\lambda_y$ is $O(R^{-\gamma})$. Each has pointwise bound $O(R)$ since $\lambda_y$ has mass at most one. Interpolate and sum to obtain a density in $L^{1+\delta}(\nu\times dt)$ for any sufficiently small $\delta>0$. The smooth low-frequency term is harmless. The identification with the original measure follows by distributional convergence; equivalently use a countable dense set of compactly supported test functions on the line and Fubini. Thus for almost every $y$ the original pinned restriction has this density.


## 5. Smooth strata and completion

Decompose each measure into countably many restrictions to smooth $k$-patches and a remainder charging none, by maximizing the mass of countable unions as in [inverse.md](inverse.md). The diffuse pair has been treated; take a sequence of the fixed relations $\Gamma$ there with masses tending to one. Their union has full mass, and further restrictions can only decrease the positive densities.

Suppose the source is supported on a smooth $k$-patch $N$. On the open locus where the ray $x\to y$ is not tangent to $N$ at $x$, restrict to small separated products where $x\mapsto\pi_y(x)$ on $N$ is uniformly inverse Lipschitz. Then the required cap bound holds with exponent $s>u$ on the entire product. If it is instead the pin measure that lies on a smooth $k$-patch, the same transversality at $y$ gives a uniform $t$-cap bound on $y\mapsto \pi_x(y)$. For fixed distinct $x,x'$ the set of $y$ with $|\pi_y(x)-\pi_y(x')|\le r$ has mass $O(\min(1,(r/|x-x'|)^t))$ by local geometry part 2 in [radial.md](radial.md). Integrate twice in $\mu$ to get $O(r^v)$ with $u<v<\min(s,t)$. Delete pairs where the source mass in the $r$-cap around $\pi_y(x)$ exceeds $R^{\sigma/2}r^u$ at any dyadic scale $R^{-1}\le r\le1$. The total cost is $O(R^{-\sigma/2}\sum r^{v-u})=O(R^{-\sigma/2})$. Centring a doubled cap at a surviving point proves exactly the required estimate. Again $\Gamma_N=\Gamma$ is the full local product.

For the remaining tangent incidences a diffuse factor contributes no mass, since the opposite point lies on the exponential of the tangent $k$-plane. When both measures are on smooth $k$-patches and $s,t>k-1$, the tangent calculation of [main.md, §2](../riem/main.md) applies at almost every such pair. More explicitly, for fixed $y$ on the pin patch $M$ the $x$'s lie on $\exp_y T_yM$ and the source patch. At points of different tangents the intersection lies locally in a $(k-1)$-patch, a null set for the source measure. At equality of tangent spaces, varying $x$ in the source differentiates as on $\exp_y T_yM$; the radial derivative of $D$ is nonzero and the angular derivatives of $d_yD|_{T_yM}$ have rank $k-1$ by strict convexity and the positive Hessian of the squared norm. Thus the phase $\tau D(x,y)$ has full mixed rank $k$ from $x$ to $(y,\tau)$ for $\tau\asymp 1$.

On a sufficiently small product the operator $T_R$ with this phase multiplied by $R$ and smooth cutoffs has $L^2(dx)\to L^2(dy\,d\tau)$ norm $O(R^{-k/2})$, by integration by parts in the adjoint composition and Schur. Cut $\mu$ off smoothly in frequency at a sufficiently large fixed multiple of $R$, costing $O_M(R^{-M})$ pointwise in the oscillatory integral by nonstationarity of higher frequencies. The truncated $L^2$ norm is $O(R^{(k-s)/2})$ by the ball bound. The output likewise has negligible frequencies above $CR$ in $y$ by integration by parts in $y$, uniformly in $\tau$ directly before applying the source truncation. Passing from $dy$ to $d\nu$ therefore costs at most $O(R^{k-t})$ on the squared norm: reproduce the low frequencies by a Schwartz convolution on scale $R^{-1}$, apply Cauchy–Schwarz in the convolution, and integrate its absolute kernel against $\nu$. Restoring $dr=R\,d\tau$ bounds the averaged pinned shell energy by

```math
 O(R^{k+1-s-t}).
```

This is summable as $k+1\le d<s+t$. Plancherel gives the pinned $L^2$ conclusion here. All reductions use only countable local restrictions. This completes the claim.
