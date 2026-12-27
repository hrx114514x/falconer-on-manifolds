# Critical regular pins, exceptional pins and tree configurations

Use the setting and notation of [pinned.md](pinned.md), including the local chart hypothesis. All statements allow smooth strongly convex reversible Finsler distances. One can also use the directed variant in [oriented.md](../riem/oriented.md) with the forward geodesic orientation based at the first argument and the reverse metric at the second. Only the positive stationary branch in (10) is needed.

**Dimension form.** Suppose $\mu$ is $s$-Frostman, $\nu$ is $t$-Frostman. Put

```math
 h_*=\min\{1,\ 1+s+\min(s,t,d-1)-d\}.
```

For any $0<h<h_*$ there exists $\epsilon_h>0$ such that if $\nu$ is carried by countably many sets of upper box dimension $<t+\epsilon_h$, then for $\nu$-almost every $y$ the lower local dimension of the measure $(x\mapsto D(x,y))_\#\mu$ is at least $h$ almost everywhere in that measure. In particular all positive $\mu$-measure source sections, even specified differently for different pins, give distance sets of dimension at least $h$ at such pins.

For local sets $E,F$ with $\dim_H E\ge d/2$, $\dim_P F=\dim_H F\ge d/2$, every $\eta>0$ satisfies

```math
 \dim_H\{y\in F:\dim_H D(E,y)<1-\eta\}<\dim_H F .
```

There is no packing-dimension condition on $E$. Here $E,F$ may be taken compact, or Borel after passing to a compact source of sufficiently close dimension. The displayed bad set is then contained in a Borel bad set because for compact images the Hausdorff content conditions can be tested on finite rational open covers. To see the estimate, choose $h>1-\eta$ below one, and choose $s,t$ just below the respective dimensions so $h<h_*$ and the allowed $\epsilon_h$ exceeds $\dim_H F-t$. This is possible by fixing a noninteger $u$ strictly between $h+d-1-\dim_H E$ and $\min(\dim_H E,\dim_H F,d-1)$, taking $u>0$, and keeping it fixed as $s,t$ approach the dimensions. A bad subset of dimension $>t$ would carry a $t$-Frostman measure by compact extraction, to which the dimension form applies.

**Proof.** In [pinned.md](pinned.md) take $0<u<\min(s,t,d-1)$ noninteger with $1+s+u-d>h$. All preparations only require these strict inequalities. For the expansion in §§2–4 take $J$ large and $\epsilon_h,\sigma,\xi$ small so the squared shell estimate is now $O(R^{1-h'})$ for some $h<h'<\min(1,1+s+u-d)$. Indeed the upper bound in the first line of the squared shell estimate is $O(R^{d-s-u+u(2/3)^J+4\xi+J(2\epsilon_h+20d\sigma)})$. The TV error is still $O(R^{-c'})$ in the pin average. In §5 the two-patch bound $R^{k+1-s-t}$ suffices because $k+1\le d$ and $t>u$. In all these estimates the numerical margin permits $s,t$ to decrease a little with $\epsilon_h$ fixed.

Here is the needed passage from shells to all measurable pin sections. It applies to each fixed restricted family of positive measures $\lambda_y$ obtained by the preparation, with masses bounded by one. Let $K$ be a nonnegative Schwartz function on the line with integral one, Fourier transform compactly supported, and $K\ge c>0$ for $|x|\le 3$ (square a dilated bandlimited Schwartz function nonzero at zero). Write $K_R(t)=RK(Rt)$. For $R=2^N$ one has

```math
 K_R*\lambda_y = U_R(y,t)+V_R(y,t),\qquad
 \|U_R\|_{L^1(\nu\times dt)}=O(R^{-\gamma}),\qquad
 \|V_R\|_{L^2(\nu\times dt)}=O(R^{(1-h')/2})
```

for some $\gamma>0$. Indeed insert a smooth dyadic partition in the multiplier $\widehat K(\xi/R)$. For bands $2^j$ between $R^a$ and $C R$ use the corresponding approximants $\lambda_{y,2^j}$ and put the discrepancies into $U_R$. The convolution kernels have uniformly bounded $L^1$ norm, so summing costs $O(R^{-ac'})$. Put the approximated bands into $V_R$, whose $L^2$ cost is bounded by the geometric sum of $O(2^{j(1-h')/2})$ by Plancherel. The frequencies below $R^a$ of the original measure cost $O(R^{a/2})$ in $L^2$, admissible for any $0<a<1-h'$.

Let $C_R(y)$ be the union of dyadic intervals of length $1/R$ with mass at least $R^{-h}$ under $\lambda_y$. There are at most $R^h$ such intervals and the selection is Borel. By the lower bound on $K$,

```math
 \int\lambda_y(C_R(y))\,d\nu(y)
 \lesssim \int_{t\in C_R(y)}(K_R*\lambda_y)(t)\,dt\,d\nu(y)
 \lesssim R^{-\gamma}+R^{-(h'-h)/2}.
```

The same estimate holds for the mass on neighbouring intervals, by enlarging the domain of integration by $2/R$. Summation gives the lower local dimension assertion by Borel–Cantelli. Countably many restrictions suffice since each positive restricted measure vanishes on every set of dimension $<h$ for almost every pin. The countable sum has the same vanishing property, which forces lower local dimension at least $h$ by the covering argument in [inverse.md](inverse.md), part 1.

**Trees.** Suppose every vertex of a finite tree has its own measure supported in the local ball. If for every oriented edge from parent to child the one-edge pushforward from the child with the parent fixed is absolutely continuous for almost every parent, then the simultaneous distance vector is absolutely continuous with respect to Lebesgue measure for almost every fixed root. This applies in particular with the same regular measure of exponent $s>d/2$ at every vertex, or with arbitrary source measures at leaves under the inequalities of [pinned.md](pinned.md). To prove it delete a leaf distinct from the root. For a Lebesgue null set in the distance vector space, almost all sections parallel to the deleted coordinate are null. The induction hypothesis makes this true at the previously generated vector almost surely. For almost every previous labelling the conditional distribution of the missing coordinate is absolutely continuous by the one-edge hypothesis; this includes the case in which the parent is the root by fixing the full-measure set of admissible roots. One can equivalently disintegrate the joint law against the root and apply this argument to obtain absolute continuity against root law times Lebesgue measure, hence the asserted statement simultaneously for all null sets.

The same argument at the level of dimensions gives the sum of the one-edge lower dimensions. Indeed for any fixed root outside the exceptional sets, if a Borel set carries positive mass of the distance vector, then on a set of previous vectors of positive measure its sections have positive conditional probability. The conditional probabilities are mixtures of the one-edge laws over the previous labels giving that vector. Almost every such mixture vanishes on every set of dimension below the one-edge bound because the full-measure set of good previous labels has conditional mass one. The slicing lower bound for Hausdorff dimension adds the one-edge bound to the dimension of the positive set of previous vectors. For completeness, for an analytic set with fibres of dimension $\ge h$ on a Borel base of dimension $\ge b$, choose exponents $h_0<h$, $b_0<b$, restrict to a positive part of a $b_0$-Frostman measure on which the fibre $h_0$-contents are uniformly bounded below, and integrate the costs of ball covers. For the compact positive-mass subset sufficient here, fibre contents are Borel by finite rational open covers. Each ball of radius $r$ contributes at most $C r^{h_0+b_0}$. This proves the required sum after taking limits.

In particular an arbitrary finite tree with a fixed root pin has the full number of edge dimensions at the critical dimension when the common Borel set has equal Hausdorff and packing dimensions $d/2$, outside a pin set of strictly smaller dimension for any prescribed positive dimensional deficit. In applying this assertion one can choose the exponents $s,t$ near $d/2$ uniformly across the finitely many edges, and test any bad set of root pins using a separate Frostman law there. At the supercritical threshold the resulting pinned tree distance set has positive Lebesgue measure. Distinctness of the chosen vertices costs no mass since all measures used are nonatomic.
