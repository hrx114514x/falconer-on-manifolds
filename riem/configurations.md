# All finite simple graphs, in all dimensions

This consequence of [pins.md](pins.md) uses the freezing argument of [the planar configuration note](../geo_eikonal/graph-fourier.md) with a further disintegration step because in higher dimensions the admissible source restrictions may depend on the chosen pin.

Let E⊂ℝ^d be compact, dim_H E>d/2. There is one set B of dimension at most d/2 (or the smaller applicable bound of pins.md) such that the following holds for every y outside B. Fix any finite simple graph with at least one edge, specify one vertex to be at y, and place all others in E, with distinct locations for all vertices. The set of joint edge-length vectors has positive Fourier dimension in the full Euclidean space with one coordinate per edge. In particular arbitrary cycles and cliques are allowed. This assertion does not give positive volume in that space. Even a single probability supported on a compact subset of those joint vectors with a power Fourier bound suffices.

**The one-edge input.** On separated bounded patches, for the source and pin exponents permitted by pins.md, there are countably many Borel sets Γ covering almost every pair, each with

```math
 \int\sup_{R\le |r|\le 2R}
    \left|\int e^{ir|x-y|}1_\Gamma(x,y)b(x)\,d\mu(x)\right|d\nu(y)
       \lesssim R^{-\gamma},\qquad |b|\le1 .                            \tag{1}
```

Here b is measurable and fixed inside the outer integral; the constants do not depend on b. The exponent may depend on the chosen set. This follows directly from the selection estimate and the decomposition there, which allow arbitrary separate weights. In the double-tangency case, b is unaffected by the integrations by parts in the adjoint kernel, since no source derivative is taken. For each fixed r the integral against one further bounded pin weight is therefore bounded by the same right-hand side. We will use this weaker consequence on edges with both endpoints free.

**Assembly.** Work first with a pin probability ν of any admissible exponent t. Choose pairwise disjoint compact positive-mass source restrictions for the free vertices, with probabilities μ_i, away from the pin patch. Countably many such choices suffice to treat almost every pin by separation. More concretely, start with a Frostman source at an admissible exponent s and take one more disjoint positive source restriction than the number of free vertices, with positive gaps. Around each pin there is an open patch separated from all but at most one of these pieces. Use a countable cover by such patches and compact restrictions of ν.

For every edge choose one of the countably many one-edge sets above with the corresponding measures. Multiply their indicators, use the product of the free-vertex probabilities and push this restricted product to the edge-length vector at the given y. These countably many choices together capture almost every original configuration under the full product including the pin, by Fubini. Thus almost every pin has a choice with nonzero mass. Its pushforward is supported on the compact configuration image of the disjoint pieces. Fix a choice below. Let R be dyadic and R≤max_e |r_e|≤2R. Take a small positive η.

If some free-free edge has |r_e|≥R^η, freeze all vertices other than its two endpoints. All other weights and phases factor between the two endpoints, since the graph is simple. The weaker one-edge bound gives power decay uniform over all frozen data and frequencies. Integrate those data out.

Otherwise choose a root edge attaining the maximum. Freeze all free vertices except its free endpoint i, denoting the frozen tuple by z. Apart from factors of modulus at most one independent of x_i, the integrand at this vertex is

```math
 1_{\Gamma_{iy}}(x_i,y)\, e^{ir_{iy}|x_i-y|}
     b_z(x_i)\, \exp\Big(i\sum_{ij\,\mathrm{free}} r_{ij}|x_i-z_j|\Big).
```

Here b_z is the product of the free-free indicators touching i; in particular it does **not** depend on the pin. The last factor has Lipschitz constant O_G(R^η). Partition the i-patch into O(R^{2dη}) cells of diameter O(R^{-2η}) and replace this last factor by a constant on each cell, with uniform error O_G(R^{-η}). For the other factors, sum the shell suprema of the one-edge integrals with the fixed-by-z weights b_z1_cell. Integrate the sum first in z with its unrestricted product measure. This Borel upper bound has ν-mean O(R^{2dη−γ}) by (1). Thus if (2d+2)η<γ, Markov and Borel–Cantelli bound it by O_y(R^{-η}) for almost every y on all large dyadic shells. Take the minimum permissible η over the finitely many edges. This yields power decay in every frequency direction for the choice, simultaneously for the countably many choices. If the root is isolated the first case always applies.

Finally the set of pins admitting some power-decaying probability on a compact configuration image with pairwise gaps at least 1/n is Borel after union over integers n. Indeed on bounded pin boxes, the graph of the compact image relation is closed, by compactness of E and the gap condition. The argument with weak convergence and rational frequencies in pins.md then applies to the vector image. Therefore an exceptional set of dimension above the asserted bound would admit an admissible Frostman law after compact restriction, contradicting the almost-everywhere result. Take the countable union over graphs and choices of the root. □

For an unpinned graph the proof is shorter: take a good product restriction of positive mass and always freeze at an edge of largest absolute frequency. The unpinned version holds also in the local metric setting of main.md, using its shell estimates with separate weights, by the following observation. Every restricted Fourier integral has a bounded first derivative in frequency, so the squared shell bound for the approximant gives a pointwise power bound on the inner shell (a peak of height h has width at least a constant times h). The power total variation approximation passes it to the limiting restriction, uniformly in both bounded separate weights. On the classical products of main.md use Cauchy–Schwarz in the second weighted endpoint and the mixed rank argument, with no derivative on either weight. This supplies the needed unpinned one-edge bound.
