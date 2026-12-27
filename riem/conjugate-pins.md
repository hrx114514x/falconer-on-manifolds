# Recovering a mixed derivative at conjugate pairs by symplecticity

This argument is global. Let M be a complete real analytic Riemannian manifold of dimension d. The same proof works for a complete real analytic strongly convex reversible Finsler metric, analytic off the zero section. Take two finite measures μ,ν with local ball exponents s,t>0. For s+t>d, the part of the pinned distance law coming from **minimizing geodesics with conjugate endpoints** is absolutely continuous for ν-almost every pin. It is enough for at least one minimizing branch to be conjugate. Multiple minimizing branches are allowed.

In particular if the pin law is carried by countably many C¹ hypersurfaces, the **entire** pinned law is absolutely continuous almost surely, with no common normal chart assumption. The lower-dimensional version for the same pieces, when d−1<s+t≤d, gives dimension at least 1+s+t−d on every positive source-mass section. This statement uses ordinary distance without endpoint potentials.

## 1. Smooth selections on endpoint strata

Use cotangent variables off zero with Hamiltonian H(y,p) equal to half the squared dual norm. Write the time-one geodesic flow as

```math
                 (y,p)\longmapsto (X(y,p),Q(y,p)).
```

It preserves the symplectic form. On coordinate charts let A=D_yX, B=D_pX, and use the endpoint map L(y,p)=(X(y,p),y). Conjugacy means c=dim ker B≥1. The domain where the flow is defined for unit time is open. Compact and countable localizations are always understood.

The initial data admit a countable covering by real analytic patches on each of which L has constant rank as a **restricted map**, and c is constant. For an elementary construction, first work in connected coordinate patches. On each such patch take the maximum rank of B there, separate the open set realizing that maximum, and cover the remainder by lower-dimensional analytic patches using a nonzero maximum minor. At a zero of a nontrivial analytic function, a partial derivative vanishes with nonzero gradient, by taking a derivative of one less than the first nonzero order at the point. Use all such derivative hypersurface patches, allowing them initially to include extra points, and recurse on their dimension with the original rank tests. Where B has constant rank, repeat with the derivative of the restricted map L. On a smaller patch use that patch's tangent derivatives afresh. This terminates by dimension, including zero-dimensional strata. Neighbourhoods where a maximum minor is nonzero need no dimension reduction for that rank test.

By the constant rank theorem, shrink each patch into countably many pieces with embedded local image Z in endpoint space and analytic local right inverses p=p(x,y) on Z. There is a minor issue about the lengths of the chosen branches. Arrange the coordinates of the constant rank theorem in product boxes with **connected fibres**. The action H(y,p) is constant on each fibre, since its differential along any smooth variation of geodesics is

```math
                   dH=Q\cdot dx-p\cdot dy .                           \tag{1}
```

Indeed the action on unit time equals H by two-homogeneity, and Hamilton's equations give the displayed boundary variation. Thus if some initial datum in the box realizes the distance for a pair, the chosen section in that box also realizes it. We need not make a global selection of minimizing branches. Extend p and the action S=H(y,p(x,y)) smoothly from Z to an ambient neighbourhood, using the local submanifold coordinates. Work off the diagonal with S>0. Restrict only at the end to pairs in Z with 2S=D(x,y)^2. These are Borel conditions. Every minimizing conjugate pair is covered by one of the c≥1 pieces.

## 2. Product directions along an incident set

Decompose both measures by smallest C¹ patch dimension as in [c1-rank.md](c1-rank.md). Write M₀,N for the source and pin patches of dimensions m,l with local parameters u,v. For product-almost every incident pair in Z the tangent space of Z contains

```math
                (T_xM_0,0)\quad\text{and}\quad(0,T_yN).
```

Indeed take smooth local defining equations, first fixing y and differentiating along the first patch at almost every zero, then fixing x and doing the same on N. A nonzero differential would place a positive part on a lower-dimensional C¹ patch. Fubini gives both conclusions. Only tangency on the incident set has been used.

Differentiating X(y,p(x,y))=x on Z in these directions yields

```math
   B D_xp[h]=h\quad(h\in T_xM_0),\qquad
   Ak+B D_yp[k]=0\quad(k\in T_yN).                                    \tag{2}
```

Moreover d_v S=−p|_{T_yN}, in the v coordinate frame, by (1). The latter equality on the incident set gives

```math
                    D_u d_v S=-D_u p|_{T_yN}                           \tag{3}
```

at almost every incident pair. More explicitly, fix y at which the preceding equality of the first derivatives holds for almost every incident x. Its componentwise difference is C¹ in x even for a C¹ pin chart, because the pin frame is held fixed. On its zero set the tangential derivatives along M₀ vanish almost everywhere by the same minimum-dimension argument. This proves (3) without differentiating a merely measurable choice of geodesics.

## 3. Recovering exactly the lost rank

Let K=ker B, a c-dimensional subspace of the pin cotangent space. For any k∈T_yN and h∈K, both (k,D_yp[k]) and (0,h) are sent to **vertical vectors** by the differential of the Hamiltonian flow, by (2). Their final symplectic pairing is zero. Their initial pairing equals h(k) up to sign. Hence

```math
                  K\subseteq (T_yN)^\perp ,
```

where the right side denotes the covector annihilator. On the other hand U=D_xp[T_xM₀] has dimension m and U∩K=0 by the first identity of (2). Therefore

```math
       \dim(U\cap (T_yN)^\perp)\le d-l-c,\qquad
       \operatorname{rank}D_u d_v S\ge m+l-d+c .                        \tag{4}
```

This is the extra dimension needed for pinned absolute continuity. The corank of the endpoint map supplies an equal number of independent covectors already in the annihilator that cannot be lost a second time on the source tangent image.

At conjugate pairs c≥1, apply [c1-rank.md (1)](c1-rank.md) to the smooth ambient phase τS and the C¹ parametrizations in u and (v,τ), using the minor from (4). The frequency-integrated pinned shell on a small product has bound

```math
   O_\epsilon\big(R^{m+l+1-r-s-t+\epsilon}\big)
       \le O_\epsilon\big(R^{d+1-c-s-t+\epsilon}\big),
```

where r is the mixed rank in (4); for a nonpositive lower bound the trivial rank zero estimate is also sufficient. The extra 1 is from restoring frequency length. Each product neighbourhood works before imposing the incident restriction. Summation gives an L² density when s+t>d+1−c and finite α-energy for α<min(1,s+t−d+c) when positive. In passing from the smooth extension to its true distance branches, use domination of the restricted positive measures. The map S↦√(2S) is locally bi-Lipschitz off zero. Countable covers and Fubini prove the assertion on all conjugate pieces. In fact the displayed c-dependent bounds hold separately for every corank.

## 4. Nonconjugate branches when the pins are on hypersurfaces

At a nonconjugate pair use the inverse function theorem for L directly. It gives a smooth branch of S on an open product. At the end restrict to the Borel set where the branch realizes the distance. For l≤d−1 put H_y=T_yN. On the branch, x↦p(x,y) is a local diffeomorphism. The map x↦(S,p|_{H_y}) has rank l+1 unless the initial velocity ∂_pH belongs to H_y. In that transverse case use ambient source dimension d and rank l+1 in the pinned estimate.

At tangencies x belongs to the local image under p↦X(y,p) of the set of p with ∂_pH∈H_y. This is a smooth l-patch since the fibre Hessian is positive definite and B is invertible. The map p↦p|_{H_y} on that patch has injective differential: if a variation h annihilates H_y and H_{pp}h∈H_y then h·H_{pp}h=0, so h=0. The smallest-patch argument with y fixed now gives full mixed rank m on the actual source patch. Thus m+l+1−m=l+1≤d. These two cases give the same conclusions as [hypersurface-pins.md](hypersurface-pins.md), now with no restriction on branch length. Countably many open branch products cover all nonconjugate minimizers. Combined with §3 this proves the global assertion. □

For smooth metrics without analyticity the nonconjugate argument still applies, and so does §3 on every constant-rank parameter patch admitting such a smooth section. The analytic covering argument is not asserted for a general smooth critical locus.

## 5. Dropping analyticity when one dimension exceeds d−2

There is a further smooth version. For a C^∞ metric the conjugate part of the conclusions remains valid if max(s,t)>d−2. In particular on **all complete smooth manifolds of dimensions two, three and four** the all-pairs positive-length and absolute-continuity result above d/2 in [long-branches.md](long-branches.md) holds without analyticity.

Here is the exceptional-set argument. The c=1 conjugate initial data lie on a smooth critical hypersurface of the endpoint map L. Indeed the derivative of det B along radial rescaling of the initial covector is nonzero at a simple conjugacy. To see this use the differential of the flow on the initial vertical space along the fixed trajectory, with blocks B(τ),D(τ) for position and final momentum variations. At the conjugate time, for h∈ker B nonzero, D h is nonzero by flow invertibility and annihilates im B by preservation of the symplectic form. The linearized Hamilton equations give

```math
              (Dh)\cdot \dot B h=(Dh)\cdot H_{pp}(Dh)>0 .
```

Thus the crossing on the one-dimensional kernel is simple. Changing the radial scale of p is equivalent to changing the time, up to a nonsingular scalar factor on B, by homogeneity. In particular the critical hypersurface is also a smooth hypersurface in each fixed-y fibre. On its open subset where L restricted to the hypersurface has rank 2d−1, use §1 with this hypersurface as the initial patch. The symplectic argument of §§2–3 is unchanged and does not need analyticity there.

For each fixed y the remaining critical endpoint values form a set of dimension ≤d−2. For c≥2 this follows since p↦X(y,p) has rank ≤d−2 there. At c=1 off the open subset just considered, the restriction to the critical hypersurface in this fixed-y fibre likewise has rank ≤d−2. Indeed the full critical hypersurface projects submersively to y by radial transversality, so restricting L to it gives rank d plus that fibre rank.

For clarity the smooth critical-value dimension bound used here is elementary in this form. For a smooth map on an open subset of ℝ^n, decompose points of rank r using a nonzero r minor and use coordinates in which the map is (u,v)↦(u,G(u,v)), dim u=r. On the rank-r set G_v=0. Where some derivative of some component of G_v is nonzero, the point lies on a smooth hypersurface obtained from the first nonzero derivative as in §1. Apply induction on domain dimension to the countably many such hypersurfaces, where restricted rank is at most r at the indicated points. On the rest all jets of G_v vanish. On compact subboxes, cover this rest by boxes of u width h^J and v width h for arbitrary integer J. A box meeting the set has image of diameter O_J(h^J) on that box by Taylor in v at a point of the set and the bounded u derivative. The number of boxes is O(h^{-Jr-(n-r)}). This gives dimension ≤r+(n−r)/J, and J is arbitrary. The same proof with r=0 uses no u variables, and the case n≤r is immediate. Take the union over ranks.

Thus for s>d−2 the leftover pairs have zero product mass. When t>d−2 use reversal. More precisely the reversed geodesic identifies the critical initial hypersurfaces by a smooth diffeomorphism of phase space, interchanging the two endpoint factors. The corank and the rank of L on this hypersurface are unchanged. The residual sets used for Fubini are measurable after countable compact localization, since the relevant rank equalities and inequalities are locally closed conditions before projection. This proves the claimed extension.

In dimensions two and three the entire range (d−1)/2<s≤d/2 for the lower-dimensional all-pairs estimate also satisfies s>d−2. In dimension four the strict inequality here does not address two 2-Frostman laws supported on distinct distant pieces. The local single-set endpoint dimension theorem of critical.md remains available in every dimension.
