# A geodesic radial projection bootstrap in the original dimension

Write $\pi_x(z)$ for the initial unit tangent of the short geodesic from $x$ to $z$, normalized to Euclidean length in the fixed coordinate frame. Intrinsic normalization followed by any smooth pointwise sphere chart with uniform bi-Lipschitz constants gives the same cap estimates. For linear plate estimates we use the coordinate tangents themselves. The patches below are separated compact subsets of the interior of one sufficiently small strongly convex normal coordinate ball, with all geodesics in question extendible inside a larger such ball for a fixed multiple of the diameter. An invertible change of tangent frame sends a linear plate to a plate of comparable thickness. All fixed constants below may depend on these local bounds.

Here are two inputs and the historical sources for the argument. The single deep input for the linear gain below is [K. Ren, *Discretized Radial Projections in $\mathbb R^d$*, Theorem 1.8 and Definitions 1.7, 2.4](https://arxiv.org/pdf/2309.04097#page=4). It concerns incidence of **straight** tubes. The contact-interval method, the three conditional bounds, and the closed-exponent bootstrap adapt [Burstein–Iosevich–Yavicoli, *Falconer's conjecture through descent and chaining*, §§5–6](https://arxiv.org/pdf/2611.14867#page=44), hereafter BIY, which in turn credits OpenAI's distance argument. No projection of an entire curved geodesic to a lower-dimensional geodesic is asserted.

## Statement

Let $\mu,\nu$ be probability measures on the two patches satisfying a common $s$-Frostman bound, $1<s<d$, and let $s-1<\tau\le\min(s,d-1)$. Suppose $G_N$ are Borel sets of pairs, for arbitrarily large integers $N$. For either endpoint, the directional fibre is the image under $\pi_x$ of the opposite measure restricted to the corresponding section of $G_N$, without renormalization. For each integer $q\in[s-1,\tau)$ assume these two families of directional fibres obey

```math
 \lambda\{w:\operatorname{dist}(w,V)\le r\}\le C r^\zeta
 \quad(2^{-N}\le r\le1,\ \dim V=q+1)
 \tag{1}
```

for every linear subspace of the stated dimension, with some fixed $\zeta>0$. If the interval contains no integer, there is no assumption (1).

Then for every $e>0$ there is $c(e)>0$ such that for all sufficiently large admissible $N$ one can delete $(\mu\times\nu)$-mass at most $O(2^{-c(e)N})$ from $G_N$ and obtain, at **every** pin on both sides, the cap bound

```math
  \lambda(B(w,r))\le 2^{eN} r^\tau\qquad (2^{-N}\le r\le 1).
 \tag{2}
```

In particular when $s=d/2+\chi$ with $0<\chi<1/2$ and $\tau=d/2$, the even case (including dimension two) requires no plates. In odd dimension $2m+1$ it suffices to avoid $(m+1)$-planes in the two tangent spaces. If the $G_N$ contain a common positive-product-mass set $G$, one obtains on a positive part of $G$ a fixed all-scale bound $C_\epsilon r^{\tau-\epsilon}$ for every prescribed $\epsilon>0$ by summing the deletions for $N$ large enough. A single part works simultaneously for exponents below $\tau$ by a countable choice of starting scales.

## Linear gain needed at one intermediate scale

Fix $0<q<d-1$ and $q<t\le d$. There exist $\eta,c>0$ for which the following holds at all sufficiently small dyadic scales $\delta$. A bounded point subprobability $\alpha$ in $\mathbb R^d$ obeys the $t$-ball bound with loss $\delta^{-\eta}$ from scale one down to $\delta$. Every angular subprobability $\beta$ to be tested obeys the $q$-cap bound with the same loss on that range, and for integer $q$ also (1) with loss $\delta^{-\eta}$ on that range. Fixed constants can be absorbed by decreasing $\eta$. Fix a width $C_0$. There is one Borel set $B_\alpha$ of directions depending only on the point law and the geometric parameters, such that

```math
 \beta(B_\alpha)\le\delta^c
 \quad\text{for every such }\beta.
 \tag{3}
```

Outside $B_\alpha$ no union of at most $\delta^{-q-c}$ parallel tubes of width $C_0\delta$ in the given direction captures mass at least $\delta^c$.

To construct the Borel superset of bad directions, move the spatial anchors of the tubes to a fixed $\delta$-mesh in a bounded region, increasing the width by a fixed amount. The maximum of the captured masses over lists of those anchors is measurable by integration, and on the bad set one may choose the first successful list. Suppose suitable $\eta,c$ did not exist. Taking both to zero, one gets a sequence $\delta\downarrow0$ with losses $\delta^{-o(1)}$, at most $\delta^{-q-o(1)}$ tubes per direction and incidence mass $I\ge\delta^{o(1)}$ against some angular subprobability, since both the bad direction mass and captured point mass have subpower lower bounds. Normalize the two measures at subpower cost. Put $k=\lfloor q\rfloor$. Besides cap decay at exponent $q$, the angular measure has a power bound at exponent $\kappa>0$ about all linear $(k+1)$-planes, with subpower loss. For $q=k$ this uses (1), decreasing $\kappa$ if necessary so $\kappa\le q$. Otherwise cover the relevant part of the sphere by $O(r^{-k})$ caps of radius $O(r)$ and take $\kappa=q-k$.

Sample $n=\lceil\delta^{-q}\rceil$ independent direction labels. With failure probability smaller than any fixed power of $\delta$, counts on every cap of radius $r\in[\delta,1]$ and every $(k+1)$-plate of width $r$ are bounded by

```math
  \delta^{-o(1)} n r^q,\qquad \delta^{-o(1)} n r^\kappa
 \tag{4}
```

respectively. Indeed, round centres and planes to nets of mesh comparable to $r$ at dyadic scales, with bounded enlargement of radius. The nets have total size polynomial in $1/\delta$. Apply the binomial tail $(e\,\mathbb E X/j)^j$ for $j$ a large multiple of the corresponding bound plus $\log^2(1/\delta)$. This is still a subpower enlargement since both $nr^q$ and $nr^\kappa$ are at least one. Fix such a sample for which the empirical incidence mass is at least $I/2$, possible by averaging. Points incident to at least $In/4$ of the labels have mass at least $I/4$.

Sample $\lceil\delta^{-t}\rceil$ points from that restricted law after normalization. The same count bound applies for balls, with exponent $t$. Discard multiplicities by keeping one point per occupied $\delta$-cube. There are $\delta^{-t+o(1)}$ selected cubes satisfying the $(\delta,t,\delta^{-o(1)})$ condition of Ren, with a witnessing point in each. We may make a fixed dilation and translation at the outset to put all selected cubes inside $[0,1)^d$ and make the enlarged covering tubes have width $\le\delta/2$. Replace each covering tube by a containing tube from Ren's $\mathcal T^\delta$ (his §2), changing slopes by $O(\delta)$; retain for each point just one covering tube per incident sampled label. There are at most $\delta^{-2q-o(1)}$ distinct tubes altogether. At each selected cube the resulting family of distinct tubes has at least $\delta^{-q+o(1)}$ members by (4) at $r\asymp\delta$, counting antipodal caps together. A tube contained in an $(r,k+1)$-plate has direction within $O(r)$ of its direction plane (the bounded axes have length comparable to one), and the corresponding assertion for an $(r,1)$-plate uses two caps. Therefore (4) gives both required local tube estimates with subpower loss. Ren's Theorem 1.8 with exponents $(q,t,\kappa)$ and index $k$ forces at least $\delta^{-2q-\epsilon_*}$ tubes for some fixed $\epsilon_*>0$. Here $k\le d-2$, $q<k+1$ and $t>q\ge k$. This contradiction proves (3). In particular the straight linear estimate is obtained in the full ambient dimension, even for nonintegral $q$ close to the next integer.


## Local geometry

All of this proof applies also to smooth, strongly convex, **reversible Finsler** metrics, with smoothness understood off the zero section. In that case use local Euclidean normalization of the initial velocities. The geometry used for the bootstrap is exactly the following.

1. The maps $z\mapsto\pi_x(z)$ are uniformly $C^2$ on slightly enlarged separated patches. Their derivatives on the source have rank $d-1$, kernel spanned by $\pi_z(x)$, and smallest nonzero singular value bounded below. Indeed $\pi_x$ is normalization after $\log_x$, and its fibre is a geodesic. At its other end the reversed geodesic gives the reverse tangent, by reversibility. All constants can be chosen on compact sets off the diagonal.
2. If $|\pi_x(z)-\pi_x(z')|\le h$ then $\pi_z(x)$ is in one of two caps centred at $\pm\pi_z(z')$ of radius $Ch/|z-z'|$, for $z\ne z'$. To see this, keep the radial parameter of $z'$ from $x$ and replace its direction by that of $z$. The resulting point $z''$ satisfies $|z'-z''|\lesssim h$ and lies on the same geodesic as $x,z$. If $|z-z'|\lesssim h$ the bound is trivial; otherwise use the Lipschitz bound $O(1/|z-z'|)$ for $\pi_z$ near $z'$ and the two possible directions along the geodesic. For the Finsler assertion near the small diagonal, the coordinate map $\exp_z(rv)=z+rv+O(r^2)$, $|v|=1$, has remainder bounds after any fixed number of angular derivatives and after one radial derivative (losing one power of $r$). This follows by solving the smooth unit-speed geodesic ODE on the compact set of unit directions for small time, using positive homogeneity of the spray. Thus $D\exp_z=I+O(r)$ away from velocity zero and the inverse has uniformly bounded derivative there. No $C^2$ bound on $\log$ at zero is required.
3. A tube of angular radius $r$ at $x$ pulls back on a separated patch into an $O(r)$-neighbourhood of a geodesic segment of uniformly bounded length. Cover by $O(1/r)$ balls to obtain the starting cap exponent $s-1$.

## One-scale improvement

Fix $q$ with $s-1\le q<\tau$. Use $q<t<s$ and (3) at exponents $q,t$. The input is any pair set $G'$ whose two directional fibres have cap bounds $R^\epsilon r^q$ on $R^{-1}\le r\le 1$, $R=2^N$, and, at integer $q$, (1). We show that for a sufficiently small fixed $\epsilon>0$ and some $b>0$ one may remove mass $O(R^{-b})$ so that both families of fibres give mass $\le R^{-q-b}$ to every cap of radius $R^{-1}$. No complexity assumption is made on $G'$.

We give details to keep the quantifiers uniform. Use a source measure $\rho$ and pin measure $\nu$ (one of the two orders of the original pair), and write $G'_x$ for the section in the source and $(G')^z$ for the section in the pins. Use a bounded coordinate cube containing the source, scaled to unit size. Choose a small fixed $\lambda>0$. Write $Q_j(z)$ for the dyadic cube at depth $j$ containing $z$. Except on a set of mass $\le (N+1)^2R^{-\lambda}$ one has for all $0\le i\le j\le N$

```math
 \rho(Q_j(z))\ge R^{-\lambda}2^{-d(j-i)}\rho(Q_i(z)).
```

Indeed each parent has exactly $2^{d(j-i)}$ children. Partition the remaining points according to the integer part of $-\log_2\rho(Q_j(z))$ at the mesh of depths of step $\lfloor\sqrt N\rfloor$, including $0,N$. There are $R^{o(1)}$ classes. For each class $C$ choose a representative and put $m_j=-N^{-1}\log_2\rho(Q_j)$ along its ancestry. Set

```math
 m(u)=\min_{0\le j\le N}\{m_j+d(u-j/N)_+\}.
```

It is nondecreasing, $d$-Lipschitz, $m(0)=0$, and $m(u)\ge su-O(1/N)$ by the Frostman bound. On the representative, $m_j-\lambda\le m(j/N)\le m_j$, by the displayed child estimate. Monotonicity between the sampled depths and the mesh accuracy therefore give, for every $z\in C$,

```math
 R^{-m(j/N)-O(\lambda)}\le\rho(Q_j(z))\le R^{-m(j/N)+O(\lambda)}
 \qquad(0\le j\le N).
```

Remove as **witnesses only** all $z\in C$ where some ancestor $Q$ has $\rho(Q\cap C)<R^{-\lambda}\rho(Q)$. At each depth and class this costs at most $R^{-\lambda}$, hence a total $R^{-\lambda+o(1)}$. All comparison measures below still count the original, unpruned $C$. For every remaining witness and any parent cube $Q$ on its ancestry at normalized depth $u$, the conditional law $\rho_Q=\rho|_{C\cap Q}/\rho(C\cap Q)$ satisfies

```math
  \rho_Q(B(y,C_1R^{-w}))\lesssim R^{m(u)-m(w)+O(\lambda)}
  \quad(u\le w\le1)
 \tag{4a}
```

for any fixed $C_1$, by the upper bound on each of the boundedly many depth-$w$ cubes and lower bound at the parent. Depths are rounded to adjacent integers throughout, costing only fixed factors. Estimate (4a) applies on **any** parent meeting the witness set.

Choose $a_*=(s-t)/(4d)$ and $h_*=a_*(t-q)/(2d)$. Minimize $m(w)-tw$ on $[a_*,1]$ at $A$, then minimize $m(w)-qw$ on $[A+h_*,1]$ at $B$. As in BIY Lemma 6.2,

```math
 A\ge a_*,\quad h_*\le B-A\le a_*/2,\quad 2A-B\ge a_*/2,\quad 1-B\ge 3a_*/2.
```

Indeed the first function is at most $da_*$ at $A$ and at least $3da_*$ at $1$ for large $N$, implying $1-A\ge2a_*$. From $A$ onwards the second function increases relative to its value at $A$ by at least $(t-q)(w-A)$, while at $A+h_*$ it has increased by at most $dh_*$. The required local inequalities on $[0,A],[A,B],[B,1]$ are $m(w)-m(u)\ge q(w-u)-O(1/N)$ on the outer intervals and $\ge t(w-u)-O(1/N)$ on the middle, with $u$ the respective left endpoint.

Fix a sufficiently large constant $C_2$ to cover the diameters of the radial images of the depth-$v$ cells times $R^v$ plus two. On an interval $[u,v]$ define at each witness

```math
 L_{Q,v}(x,z)=\rho_Q\{z':|\pi_x(z)-\pi_x(z')|\le C_2R^{-v}\},
 \qquad Q=Q_{\lfloor uN\rfloor}(z).
```


For either outer interval, integrate $L_{Q,v}(x,z)$ in $x$ over $(G')^z$. On an annulus $|z-z'|\asymp R^{-w}$, $u\le w\le v$, part 2 of the local geometry and the reverse cap bound give $O(R^{-q(v-w)+\epsilon})$. Combining with (4a) for $z'$ and including the innermost ball gives

```math
 \int_{(G')^z} L_{Q,v}(x,z)\,d\nu(x)
 \lesssim (N+1)R^{-q(v-u)+O(\lambda)+\epsilon}.
```

For any fixed $\theta>0$ chosen before $\lambda,\epsilon$, small enough $\lambda,\epsilon$ allow deletion of mass $O(R^{-\theta/2})$ to ensure $L_{Q,v}\le R^{-q(v-u)+\theta}$ on the surviving pairs. The integration over $z$ costs no factor for the number of cubes or classes.

For $[A,B]$ put $\delta=2^{-(\lfloor BN\rfloor-\lfloor AN\rfloor)}\asymp R^{-(B-A)}$. In a depth-$A$ parent $Q$ meeting the witnesses, rescale $\rho_Q$ to bounded size by multiplying distances by $2^{\lfloor AN\rfloor}$. By (4a) and the middle slope bound this rescaled law has the required $t$-ball bound for (3), with loss $R^{O(\lambda)}$. Reverse direction fibres have the required $q$-bound and, if necessary, (1). The fixed lower bound $h_*$ permits both losses to be absorbed in $\delta^{-\eta}$. The bad set (3) is common to all reverse laws for this $Q$. Delete the pairs with $\pi_z(x)$ in this set at cost $O(\delta^c)\rho(C\cap Q)$ by integrating first in $x$. The constant $C_0$ in (3) is chosen large enough for the following linearization and grid argument.

At any pin $x$ still represented in this parent, select a surviving witness $z_0$ only for the estimate. Taylor expansion about $z_0$ and the uniform lower singular value give, for any $z,z'\in Q$ in the source patch,

```math
 |\pi_x(z)-\pi_x(z')|\le C_2R^{-B}
 \ \Longrightarrow\
 |P_{\pi_{z_0}(x)^\perp}(z-z')|
 \lesssim R^{-B}+R^{-2A}\lesssim R^{-B}.
 \tag{5}
```

Thus if $L_{Q,B}(x,z)>\delta^{q+c/2}$ then, after rescaling, the orthogonal projection of $z$ has a ball of radius $O(\delta)$ carrying mass $>\delta^{q+c/2}$. By disjoint selection of balls followed by fixed enlargement, all such $z$ are in at most $\delta^{-q-c/2}$ parallel tubes of width $C_0\delta$ in the good direction $\pi_{z_0}(x)$. Hence their conditional mass is at most $\delta^c$. Delete these high-$L$ pairs at total cost $O(R^{-ch_*})$ after summing with weights $\rho(C\cap Q)$. No measurable choice of $z_0$ is needed, since the deletion itself uses the displayed Borel condition on $L$.

For a fixed pin and final $R^{-1}$ cap, call each descendant cell hit if it contains a surviving witness in that cap. In a hit parent $Q$ the full $C$-mass of all hit depth-$v$ children is at most $\rho(C\cap Q)$ times the local bound: use one witness in this parent and the diameter choice of $C_2$. Multiplying the three bounds and summing with weights $\rho(C)$ gives a final cap bound

```math
 O(R^{-q-(c/2)h_*+2\theta}).
```

Fix $\theta=ch_*/20$ (taking $c$ smaller if needed) and then take $\lambda,\epsilon$ as small as required above. The deletions and the gain have a common positive power $b$ by decreasing it if necessary. Repeating the proof in the opposite order and intersecting proves the one-scale assertion.

## Closing the exponent set

Call $q$ available if (2) holds for $q$ in place of $\tau$, for every prescribed $e>0$, with power-small deletion. The starting value $s-1$ is available without deletion. Availability is closed under increasing limits: at loss $e$ take an available exponent within $e/2$ of the limit and use its bound with loss $e/2$, since $r\ge2^{-N}$. For any available $q<\tau$, apply the one-scale assertion to produce $q'=\min(\tau,q+b/2)$. To obtain a prescribed loss $e$ for $q'$, take $a\in(0,1)$ with $2aq'<e$ and first retain the $q$-bound with loss $2^{a\epsilon N/2}$. Apply the one-scale assertion to that same set at every scale $2^{-M}$, $\lceil aN\rceil\le M\le N$. The losses satisfy the input requirement at every such scale. The union of all further deletions costs $O(2^{-baN})$. At larger radii the required estimate is trivial, and dyadic enlargement costs only a fixed constant absorbed by the exponent slack. Thus $q'$ is available. The supremum is available and cannot be less than $\tau$. This proves (2).
