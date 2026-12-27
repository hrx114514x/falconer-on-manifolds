# Characteristic endpoint shifts on smooth reversible metrics

A rank argument removes the size restriction on **C¹** delays on an arbitrary sufficiently small chart of a smooth strongly convex reversible Finsler manifold of dimension d≥2. This includes Riemannian metrics. No analyticity of the metric or the delays is used. This gives an alternative to the Euclidean cone incidence theorem in [unrestricted.md](unrestricted.md). We do not need the characteristic incidence to be null.

Write Q(x,y)=D(x,y)+f(x)+g(y), with f,g real C¹ near the two supports. For finite s-Frostman measures μ and ν, we consider two ranges of s.

* If s>d/2, the law of Q under μ×ν is absolutely continuous.
* For (d−1)/2<s≤d/2 the Q-image of every Borel relation of positive product measure has dimension at least 2s−d+1 when d≥3. For d=2 require positive mass outside the squares of geodesics charged by both laws. This requirement cannot simply be dropped for relations, as even affine delays can give a constant on an ordered product of line segments.

In all dimensions the proof also works on separated products of smooth reversible distances whenever the geometry for the noncharacteristic argument is available. Here we state only the small-chart result.

## 1. A rectangular mixed rank bound requiring only C¹ in the source

Use local coordinates u,v of dimensions m,l, and write D₀(u,v) for the unshifted smooth phase. Let F be C¹, G bounded Borel, and let the source and pin measures be finite s-Frostman measures in these coordinates. At one pair suppose the map

```math
              u\longmapsto
           \big(D_0(u,v)+F(u),\,d_vD_0(u,v)\big)
```

has differential of rank ≥r, where 1≤r≤min(m,l+1). On sufficiently small product patches the law λ of D₀+F+G then satisfies

```math
         \int_{B/2\le |z|\le 2B}|\widehat\lambda(z)|^2dz
           \ \lesssim\ B^{m+l+1-r-2s} \quad(B\ge 1).                   \tag{1}
```

The restrictions of the measures to smaller Borel patches are arbitrary. Constants depend on the original ball bounds and neighbourhood, not the sizes of the restrictions.

Indeed split u=(w,h) with w in r independent column coordinates. The derivative in w stays close to an injective linear map throughout a small product. Divide the h-domain into O(B^{m−r}) disjoint cubes of side B^{-1}. In each such slice and at the same v the difference of the displayed maps has norm ≥c|u−u′| whenever |u−u′|≥C/B. This follows by integrating on the w segment plus the O(B^{-1}) change in h. The domains in the estimate can be compact rectangles inside slightly larger coordinate domains.

Write z=Bτ. Apply Cauchy–Schwarz in the pin measure to remove G, then in the sum of source slices. For one slice the squared source transform integrated in v-volume and τ with smooth compact cutoffs is bounded by C B^{-s} times the slice mass. To see this, after squaring, the joint (τ,v) gradient of

```math
     \tau\big[D_0(u,v)-D_0(u',v)+F(u)-F(u')\big]
```

has norm ≳|u−u′| off the C/B diagonal, and higher derivatives are O_j(|u−u′|). Integrate by parts there, use the trivial kernel bound on the diagonal and sum against the Frostman bound. This uses no second source derivatives of F. For each τ the transform with a smooth v-cutoff can be reproduced at v-bandwidth C′B, up to O_J(B^{-J}) times the slice mass in supremum norm by nonstationary phase in v alone. The convolution Cauchy–Schwarz bound against the pin measure costs O(B^{l−s}) in squared norm: the convolution of the absolute reproducing kernel with the pin measure is bounded by this quantity, by the ball bound. Sum the slice masses, pay B^{m−r} for the slice Cauchy–Schwarz and B for dz. This proves (1).

In particular if m+l+1−r≤d then the exponent is at most d−2s. For s>d/2 the whole patch law is in L² by summing. At and below d/2 it gives finite t-energy for every 0<t<2s−d+1 by dyadic summation. Both absolute continuity and the finite-energy assertion pass to positive submeasures by domination, using the positive real-space Riesz kernel.

## 2. Smooth patch decomposition at all dimensions

For each law decompose first into countably many restrictions to smooth 1-patches and a remainder giving all such patches zero mass, then do the same on the remainder for 2-patches, and so on through dimension d. As in main.md take a maximal countable union in measure at each step and disjointize. A measure component on an m-patch M thus gives zero mass to **every** smooth submanifold of dimension <m. The statement includes dimension zero by nonatomicity. Smooth patches can be covered by countably many compact coordinate subpatches with bi-Lipschitz coordinates. Fix components on M,N of dimensions m,l, respectively.

We will use a consequence repeatedly. For any fixed smooth function on N vanishing on some Borel set, its tangential differential vanishes at almost every point of this set for the restricted measure. Indeed at every noncritical zero the implicit function theorem puts the zero set on a lower-dimensional smooth patch. Likewise for a smooth submanifold S in the chart, at almost every point of M∩S for the first law one has T_xM⊂T_x S. These assertions require no absolute continuity with respect to submanifold volume. With the opposite endpoint fixed the functions in these arguments are smooth; the resulting tangent conditions are measurable so Fubini applies.

## 3. At a characteristic pair

Let v=v_x(y) be the unit initial velocity at x toward y, and let p be its norming covector. Thus d_xD=−p. Let H be the fibre Hessian of half the squared norm at v. It is positive definite, p=Hv, and the differential of the Legendre map at v is H. Consider the characteristic relation

```math
                              df_x(v)=1.                               \tag{2}
```

We work off the diagonal. Geodesic directions have nonatomic laws at almost every pin in the cases under consideration. When s>1 a smooth geodesic has zero mass. In dimension two for s≤1 remove the common charged geodesic squares first. There are countably many charged geodesics for each law, disjoint modulo null sets. A pin in a geodesic of positive opposite mass belongs to a common charged one except on a null set. In particular df_x=p may be discarded on (2), since at fixed x it specifies at most one velocity. The same reasoning applies to any fixed linear subspace at x with its own restricted strictly convex norm.

For fixed x, (2) is a smooth equation in y. By §2, for almost every incident pair

```math
     df_x(W)=0,\qquad W=d_y v_x(T_yN)\subset\ker p .
```

The inclusion follows by differentiating the unit norm. Thus q=df_x−p is a nonzero covector vanishing on W. The mixed derivative d_y d_xD on T_yN has image −HW in the ambient source cotangent space.

**If the ray at y is transverse to N**, then dim W=l because the only kernel of d_y v_x is the radial line. The covector q is independent of HW: if q=Hw with w∈W then q(w)=H(w,w)=0 implies w=0. Thus using *ambient* coordinates at x and N-coordinates at y the rank in (1) is l+1. Here the first dimension in (1) is d, not m. The exponent is precisely d−2s.

**If the ray at y is tangent to N**, then x lies in S_y=exp_y(T_yN), a smooth l-patch off y. By §2 and Fubini,

```math
                         T_xM\subseteq T_x S_y .
```

One also has l≤d−1. Otherwise W is the entire tangent hyperplane to the ambient unit sphere at v. Then q annihilates this hyperplane and q(v)=0 by (2), contradicting q≠0. At fixed y, on T_x S_y the map x↦d_yD(x,y)|_{T_yN} has differential of rank l−1 with kernel the radial line. In polar coordinates on S_y this is the Legendre map of the restricted norm on the unit sphere in T_yN, with a minus sign.

If the ray at x is transverse to M, the last map is therefore injective on T_xM at the differential level. Use m,l as the two dimensions in (1) with r=m. Then m+l+1−r=l+1≤d, as required. This subcase only needs the mixed matrix, without the scalar row.

**Double tangency cannot carry the remaining characteristic mass.** If also v∈T_xM, the reverse inclusion argument gives T_yN⊂T_y S_x for S_x=exp_x(T_xM). Hence m=l, with tangent equalities on both sides. In particular W is exactly the tangent space at v of the unit sphere of the restricted norm on T_xM. Now df_x annihilates that space and df_x(v)=1. Its restriction to T_xM must be the restricted norming covector at v. For fixed x and its fixed patch M this specifies at most one v by strict convexity. The nonatomic direction assertion rules it out. This completes the characteristic argument. Interchange the roles to cover dg_y(v_y(x))=1 as well.

## 4. Assembly

The rank inequalities used at the incident pairs hold on product neighbourhoods by continuity. Use countably many such products within each component pair. Estimate (1) applies to the whole product with the appropriate coordinates, and domination treats any restrictions to the characteristic relation. No derivatives of a characteristic indicator are taken. For a positive-mass relation at the critical exponents choose a compact positive part in one such product if there is positive characteristic mass.

At remaining pairs both endpoint derivatives along the joining ray are noncharacteristic. Thus apply [scalar-graphs.md §1](scalar-graphs.md) for the above-threshold conclusion and the cone and frequency block argument in [critical-graphs.md](critical-graphs.md) for the lower-dimensional conclusion. Those arguments use only the local differential inequalities and hold for any two given C¹ shifts. This proves both assertions. □

**Examples.** This gives absolute continuity with any number of fixed vertices in the scalar graph argument in a small smooth reversible chart, provided one nonzero edge joins two independent free vertices of exponents above d/2. Freeze all other vertices and work off coincidences with the endpoints. No bound on the ratios of the coefficients is needed. In d≥3 the same reasoning gives the critical dimension bound. It also allows arbitrary additional C¹ functions at the two free vertices. These conclusions use the original metric, even if the fixed and free points lie on submanifolds with different induced distances.
