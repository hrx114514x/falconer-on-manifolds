# Singular pin measures on arbitrary planar Lipschitz curves, and a local covering criterion

In a sufficiently small two-dimensional smooth reversible chart, let μ have ball exponent s>1, let ν have ball exponent t>0, and let f be C¹ near the support of μ. With D the Riemannian or smooth strongly convex reversible Finsler distance, consider

```math
              \lambda_y=(x\mapsto D(x,y)+f(x))_\#\mu .
```

Suppose ν is carried by countably many sets K with the following local covering property for q≥1:

```math
 N_h(K\cap B(z,r))\lesssim (r/h)^q \qquad(0<h\le r\le 1).
 \tag{1}
```

Then λ_y is absolutely continuous for ν-almost every y if

```math
                             s+t/q>2.                                  \tag{2}
```

One can allow an arbitrarily small increase of q in (1) and even require (1) only for h≤r^{1+δ} for each fixed small δ>0 with constants depending on δ. In particular (2) uses an upper bound for the quasi-Assouad dimension, without requiring the Hausdorff dimension to agree with the packing dimension.

This includes every planar Lipschitz graph with q=1 and hence the threshold s+t>2, **even on a carrier lying entirely in its set of nondifferentiability**. A Lipschitz graph obeys (1) by projection onto the parameter axis and the Lipschitz bound. An arbitrary Lipschitz parametrized image need not be such a graph on the singular part, so the statement about parametrized images is made only under (1).

For a compact planar source E of dimension a>1 and K as above, the exceptional set of pins in K with zero length of the image has Hausdorff dimension at most q(2−a). This includes every prescribed Lipschitz graph at q=1. For Borel K the assertion follows directly by Frostman extraction, using upper semicontinuity of the length of compact images. For arbitrary K pass to its closure, which satisfies (1) up to constants and a harmless increase of the exponent in the restricted-scale case. Work chart by chart on separated patches, using that the diagonal has zero mass.

## 1. Full angular exponent in the plane

Write w(x,y) for the shared eikonal parameter in [geodesic.md](../geo_eikonal/geodesic.md). We use [pinned.md §§1–4](../geo_radial/pinned.md) with a change of Schur weights and an angular improvement via [line-energy.md](../geo_radial/line-energy.md). As there, all scale deletions will have power-small mass, with any fixed power sufficient. Restrict the pin law to one K at a time.

First remove the countably many components of ν on smooth curves; the assertion there follows from [hypersurface-pins.md](hypersurface-pins.md) since s+t>2. Thus assume neither law charges a smooth curve. At a fixed x the equation df_x(v_x(y))=1 on the strictly convex plane unit circle permits at most two directions. Hence this condition is null in the product. Work in countably many small separated products in a fixed angular cone about the cross-directions where the spatial map

```math
            x\mapsto (\phi(x,w)+f(x),B_w(x))
```

is uniformly bi-Lipschitz, choosing the orientation with D(x,y)=φ(x,w)−φ(y,w). This follows from the noncharacteristic condition and continuity, as in [scalar-graphs.md §1](scalar-graphs.md). The same proof for unshifted distances needs no characteristic exception.

Fix N large, R=2^N. Choose 2−s<u<min(t,1). From [plates.md](plates.md) and [radial.md](../geo_radial/radial.md) obtain the limiting positive relation Γ of mass arbitrarily close to full, its coarse approximants Γ_N constant on partitions of at most O(R^ξ) pieces per side, and G_N⊂Γ_N losing a power-small product mass as in pinned.md §1. In particular for each x the y-directions on its G_N section have cap exponent u with loss O(R^σ). Here ξ,σ>0 can be taken arbitrarily small. To start the bootstrap when the common ball exponent is ≤1 use the positive starting cap exponent supplied by removal of 1-plates, as in critical.md.

Apply [line-energy.md (1)](../geo_radial/line-energy.md) with η the **source** μ at fixed spatial scale, opposite measure ν, and relation G_N, swapping variable names in that lemma. Since the angular dimension is one and s+u>2, for each dyadic R^{-1}≤h≤1 we obtain

```math
   \int_{G_N}\mu\{x':|w(x',y)-w(x,y)|\le Ch\}\,d\mu(x)d\nu(y)
                        \lesssim R^\sigma h .
```

A fixed change of the source scale or of the aperture changes constants only. Markov at R^{2σ}h, summed over h, loses O((N+1)R^{-σ}). Enlarge caps and centre at a surviving point. On the remaining relation G_N^*, at each y, the **source** angular law has exponent 1 with loss O(R^{2σ}). This is the direction needed for the pin-side masks. No smoothness of K is used here.

## 2. Fractional powers of the child masses

Take γ=1−1/q. For any occupied pin cell P let w_P=ν(P)^γ, interpreted as one for γ=0. Ignore unoccupied cells. Use the depths a_j, lengths l_j and centres of [pinned.md §2](../geo_radial/pinned.md), with a_J/N close to one, 0≤j<J. Write Q for a parent of side H=2^{-a_j}, P for a child of side h=2^{-a_{j+1}}, and z_P for its centre. Use the following angular row test:

```math
        S_P(\omega)=\sum_{P'\subset Q:\,
        |B_\omega(z_P)-B_\omega(z_{P'})|\le 10 R^{5\sigma}h} w_{P'} .
```

Its average over the source angular law on G_N^* at any y∈P is at most

```math
                       C(N+1)R^{7\sigma}\, w_Q.                       \tag{3}
```

Indeed, for centres separated by distance comparable to r≥h, the two-cap estimate for B in geodesic.md gives angular mass at most C R^{7σ}h/r. The number of occupied P' at this separation is at most C(r/h)^q by (1), since representatives in K lie within O(h) of the centres. Hölder's inequality gives

```math
         \sum_{P'\text{ at }r}w_{P'}
               \lesssim (r/h)^{q(1-\gamma)}\nu(Q)^\gamma
                =(r/h)w_Q .
```

This cancels the angular factor. For separations O(h), including P itself, the same conclusion follows by bounded cardinality. Summing the dyadic separations proves (3). Under the version requiring h≤r^{1+δ}, at other separations r/h≤R^δ, so the crude planar counting bound costs at most R^{2δ} extra. Choose δ<σ/4, increasing the exponent 7σ to 8σ.

By Markov the cost of requiring S_P≤R^{10σ}w_Q for all tested j is power-small in product mass. As in pinned.md §2 make a smooth mask b_{j,P} equal to one on these good directions with derivative bounds C_m 2^{m l_j}. On its support the row bound still holds with 4 in place of 10 in the tube width. Indeed the differences of B vary by O(h) under an angular change O(h/H) within the parent. No light-cell deletion is made. Let b(y,ω) be the product of these masks.

## 3. The extension estimate

Use the dual induction of [pinned.md §3](../geo_radial/pinned.md), with dual input g∈L²(ν). For each parent Q at depth a_j the new bound on its dual integral U_Q is

```math
 \int |U_Q|^2\,d\omega
   \lesssim C^{J-j}R^{10\sigma(J-j)}
        2^{-t(1-\gamma)a_J} w_Q
                \|g\|_{L^2(\nu|_Q)}^2 .                               \tag{4}
```

Indeed at j=J the trivial estimate costs ν(Q)≤C 2^{-t(1−γ)a_J}w_Q. At the step from children, partition angles into caps of diameter O(h/H). Non-neighbours have negligible contribution by the angular integration by parts in pinned.md §3. The choice of depths ensures N−a_{j+1}−l_j≥c_J N and later mask derivatives obey the current derivative allowance. All negligible errors there are bounded by O_M(R^{-M})ν(Q)‖g‖², hence absorbed since ν(Q)≤w_Q after normalization. In every retained row the neighbouring children have total w_{P'}≤R^{10σ}w_Q by the support test at a witnessing angle. The same is true of columns. Use

```math
       2|U_P U_{P'}|\le
             (w_{P'}/w_P)|U_P|^2+(w_P/w_{P'})|U_{P'}|^2 .
```

The row factor is R^{10σ}w_Q/w_P; this cancels precisely w_P from the child induction. The squared norms of g on the children sum to the one on Q. This proves (4), including its usual variant for fixed-order normalized mask derivatives.

Thus the squared extension norm at the root costs O_J(R^{10σJ} 2^{-t a_J/q}). Insert this in [pinned.md (10)–(11)](../geo_radial/pinned.md). For a shift f simply include e^{ir f(x)} in the source transform. Its shell estimate (11) follows on the chosen angular cone from the bi-Lipschitz condition in §1. Stationary factors are unchanged, since f is constant in the angular variable. Retain the fixed cone cutoff on the source transform. We obtain for the approximant using Γ_N and b the squared pinned shell estimate

```math
              O_J(R^{2-s+4\xi+10\sigma J}\,2^{-t a_J/q}).
```

By (2) choose J first, then ξ and σ sufficiently small, to make this power-small. The total variation cost relative to Γ, averaged over ν, is power-small by §1 and (3). The bandpass L¹ summation in pinned.md §4 gives the density for the pinned restriction to Γ for almost every y. Taking Γ of mass approaching full gives the assertion for the entire product. □

## 4. An explicit interpolation with the packing dimension

There is a stronger criterion. Suppose additionally the pin law is carried by countably many sets of upper box dimension ≤p, with t≤p≤q. In particular p can be taken arbitrarily close from above to the packing dimension of the carrier, and q=2 is always allowed. Let v=min(1,t), A_j=1−2^{−j} and

```math
   W_J=v A_J-(p-t)\sum_{j=0}^{J-1}A_j+\frac{(t-p A_J)_+}{q}
       \qquad (J=0,1,2,\dots).
```

The conclusion still holds if

```math
                         s+W_J>2                                      \tag{5}
```

for a **single** J. Here W₀=t/q and W₁=v/2+(t−p/2)_+/q. In particular the condition with J=1 improves the pure q bound whenever p<qv and t>p/2. The switch of weights used to prove this can also be chosen separately for different carrier components. As p tends to t, using first a large fixed J recovers the regular threshold s+min(t,1)>2.

To prove (5), use the same angular improvement of §1. The condition implies s+t>2 since W_J≤t. Take a_j=floor(N(1−ρ^j)) with ρ slightly larger than 1/2 for 0≤j≤L, L≥J fixed large. These lengths decrease and N−a_{j+1}−(a_{j+1}−a_j)≥c_{L,ρ}N, preserving all oscillatory bounds. The first length is strictly below N/2, which suffices for the stationary expansion. The light-cell deletion at each selected j≤J removes y in cells Q with ν(Q)<2^{-p a_j}R^{-2σ}. This costs O(R^{-σ}) by the upper box bound (use dimension p+σ for the counting bound).

On the initial J steps use the original weights w_P=ν(P). For a surviving parent Q at depth a_j the angular average of its row sum divided by ν(Q) is at most

```math
  C(N+1)R^{9\sigma }\,2^{(p-t)a_j-v(a_{j+1}-a_j)} .
```

Indeed, write H=2^{-a_j}, h=2^{-a_{j+1}}. Each separation r between h and H contributes O(R^{7σ}(h/r)r^t), by the angular bound and the pin ball estimate. The maximum of (h/r)r^t is h^t when t≤1 and h H^{t−1} when t≥1. Divide by the parent lower bound. Thus a row threshold R^{12σ}2^{(p-t)a_j-v(a_{j+1}-a_j)}ν(Q) loses power-small mass. Smooth it as in §2.

If t>p A_J, use the fractional weights of §2 on the remaining steps j≥J. The squared dual estimate at the interface, prior to returning to the initial weights, costs

```math
        C_L R^{10\sigma (L-J)}2^{-t a_L/q}\nu(Q)^{1-1/q}
         \le C_L R^{10\sigma (L-J)+2\sigma } 2^{-(t a_L-p a_J)/q}\nu(Q).
```

This is exactly the needed switch because Q passed the lower mass test. If t≤p A_J stop at J instead, using the trivial dual bound ν(Q) there. The first J steps now contribute the product of their ordinary row thresholds relative to the parent weights. The squared shell exponent after the source factor is consequently at most

```math
      2-s-v a_J/N+(p-t)\sum_{j<J}a_j/N
         -\mathbf 1_{t>p A_J}\,(t a_L-p a_J)/(qN)+O_L(\sigma +\xi )+o(1).
```

Choose ρ sufficiently close to 1/2, then L large when needed, then σ,ξ small, to make this strictly negative by (5). The same total variation and frequency summation argument proves the assertion. □

## 5. Higher-dimensional form

Let d≥3, n=d−1, s>1, 0<t≤p≤q≤d. Retain the same local reversible metric, arbitrary C¹ shift and hypotheses on the carrier, with p an upper box bound on countably many pieces, q a quasi-Assouad bound there. Put

```math
   m=\min(s,t,n),\qquad
   b=\max\big(s-1,m,\min(n,s+m-n)\big),\qquad
   u=\min(q,b),\qquad v=\min(t,b).
```

The sufficient condition is now

```math
       s+v A_J-(p-t)\sum_{j<J} A_j
           +(u/q)(t-p A_J)_+>d                                       \tag{6}
```

for some J≥0. In particular s+t min(1,b/q)>d suffices with no packing input. If q≤s−1, this is just s+t>d. Thus **every Lipschitz graph of dimension k≤(d−1)/2**, including all Lipschitz curves that are graphs in dimension d≥3, admits the full s+t>d threshold, with no lower density or packing constraint. Indeed t≤k implies s−1>d−k−1≥k. At the same threshold we have already treated dimension one in d=2. The general statement (6) does not reach s+t>d for all higher-dimensional Lipschitz hypersurfaces.

Here are the changes. The condition implies s+t>d. Remove pin components on smooth hypersurfaces by [hypersurface-pins.md](hypersurface-pins.md). On the diffuse remainder, for fixed x the characteristic condition df_x(v_x(y))=1 is null, since the slice of the strictly convex unit sphere is either empty, a singleton, or a smooth hypersurface of the sphere. The rays over it are covered by smooth proper patches off x. Localize on noncharacteristic separated products as in §1.

We need the source directions at each y to have cap exponent arbitrarily close to b, with arbitrarily small power loss after preparation. The exponent s−1 is elementary by tube covering. For the other two terms choose a noninteger m′<m arbitrarily close to m and k=ceil(m′). If the source law charges smooth k-patches, separate them first. At almost every such source point x the direction to y is transverse to the patch for ν-almost every y, since the tangent exponential image is a smooth proper patch. Local bi-Lipschitz angular projection of the source then gives exponent s≥b. On the diffuse remainder apply [pinned.md §1](../geo_radial/pinned.md) at m′, retaining the radial bootstrap in **both** orientations. This yields the m′ exponent as well as the hypothesis of [line-energy.md](../geo_radial/line-energy.md) in reverse. As in §1 apply the latter with η the source at fixed scale, getting the exponent min(n,s+m′−n) for the integrated collision bound, with logarithmic loss at equality. When this term is useful it is positive. Markov and summation over dyadic depths obtain the desired cap bound on the retained relation with an arbitrarily small extra power loss. The coarse relations themselves do not change.

Now use any slightly smaller exponent in place of b, chosen so (6) survives, and correspondingly replace u and v. In §2 put γ=1−u/q. The count at separation r gives (r/h)^{q(1−γ)}=(r/h)^u, cancelled by the angular factor (h/r)^u, with the factors R^{O_d(σ)} as before. The terminal weight gain is 2^{-t u a_L/q}. The initial ordinary weights of §4 give max_{h≤r≤H} (h/r)^u r^t=h^v H^{t−v}. Switching back to the initial weights costs 2^{p u a_J/q} up to the same power allowance. The source factor is R^{d−s} by pinned.md (10)–(11). This gives precisely (6) by the same choices of depths and small parameters. □
