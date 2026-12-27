# Pinned absolute continuity on arbitrary smooth hypersurfaces

This consequence of the rectangular rank calculation is independent of the multiscale proof. Let D be a smooth local Riemannian distance, or a smooth strongly convex reversible Finsler distance, on a sufficiently small normal chart of dimension d≥2. Let μ,ν be finite s- and t-Frostman measures, respectively, with s,t>0. Suppose ν is carried by a countable union of smooth submanifolds of positive codimension, with **no** regularity assumption on the subset of each submanifold. Let f be any C¹ function near the source support. Define

```math
                  \lambda_y=(x\mapsto D(x,y)+f(x))_\#\mu .
```

For s+t>d the claim is that λ_y is absolutely continuous for ν-almost every y. More precisely, up to null sets the products can be covered by countably many products on each of which the restricted pinned laws belong almost surely to H^γ for every γ<(s+t−d)/2. The constants need not be summable over this cover. No individual assumption s>d/2 or t>d/2 is required.

For d−1<s+t≤d, the pinned image has Hausdorff dimension at least s+t−d+1 for ν-almost every y provided that the two measures do not charge a common geodesic. Without f this last qualification is unnecessary. The same dimension lower bound holds for the image of every positive source-mass Borel subset simultaneously at these pins.

### Proof

Use the decomposition by smallest smooth patch dimension in [rank-delays.md §2](rank-delays.md), applied to each measure separately. The pin dimension l is at most d−1. Write m for a source patch dimension. The product diagonal has zero measure. Discard pairs with an atomic direction from x to y when f is present. There are none in measure for s+t>d: a common charged geodesic would require s,t≤1, impossible. More generally it suffices that there be no common charged geodesic by the countable-family argument in that note. When f=0 we do not need to discard any directions.

Here is the exact pinned estimate on a fixed product of patches with source coordinates u of dimension m₀ and pin coordinates v of dimension l:

```math
  \int \int_{B/2\le |z|\le2B}
       \left|\int e^{iz(D_0(u,v)+F(u))}d\mu_0(u)\right|^2 dz\,d\nu_0(v)
       \lesssim B^{m_0+l+1-r-s-t}.                                      \tag{1}
```

The rank required is that of the u-differential of (D₀+F,d_vD₀). In rank-delays.md §1 omit the first Cauchy–Schwarz removing the pin-only shift, leaving the pin integral outside the square. Divide the m₀−r unselected source coordinates into B^{-1} slices. On each, integration in normalized frequency and smooth pin volume costs B^{-s} times the slice mass by the same difference gradient bound. Reproducing in v against the pin measure costs B^{l−t}. Summing by Cauchy over the slices costs B^{m₀−r}, and restoring dz costs B. This proves (1) also for restrictions of the marginal laws. Mere translation of the pinned scalar by any pin-only function has no effect.

We show m₀+l+1−r≤d on products around almost every pair. At a **characteristic** pair df_x(v_x(y))=1 use rank-delays.md §3 directly. For a ray transverse to the pin patch, take m₀=d, r=l+1 using the positive definite fibre Hessian and the tangential derivative of the characteristic condition. For a ray tangent to the pin patch and transverse to the source patch use m₀=m, r=m. Double tangencies at characteristic pairs are null. These steps use neither numerical exponent, only the smallest-patch decomposition and absence of direction atoms.

At a **noncharacteristic** pair, including all pairs for f=0, there are two cases.

* If the ray at y is transverse to the pin patch, the mixed matrix in the ambient x variables has rank l. Its rows annihilate the radial velocity at x, whereas d_x(D+f) does not. Thus m₀=d and r=l+1.
* If the ray at y is tangent, then x∈S_y=exp_y(T_yN), and T_xM⊂T_x S_y for almost every such pair. On T_x S_y the differential in x of the restricted covector d_yD has kernel only the radial line, by polar coordinates and the restricted Legendre map. On T_xM either the mixed derivative is injective, or its one-dimensional kernel is detected by d_x(D+f). Thus m₀=m and r=m, giving l+1≤d.

Use rank continuity to cover by countably many products. In the ambient-coordinate case the source law can still be restricted to its component; the coordinate dimension in (1) concerns the available rank, not absolute continuity. Each product has pinned shell bound O(B^{d−s−t}). At s+t>d multiply by B^{2γ} and sum, using Tonelli and Plancherel. At s+t≤d multiply by B^{α−1} for 0<α<s+t−d+1 and sum for finite α-energy. Take a countable sequence of exponents. For almost every pin these products cover almost every source point. Their restricted measures are positive, so a null set for length on the good products has zero total mass, and any positive-mass source subset has a positive piece of finite α-energy on at least one product. This proves both statements. □

### Consequences for exceptional pins

For a compact source E of dimension a>1, any smooth local hypersurface N and a fixed C¹ f, one gets

```math
   \dim_H\{y\in N:\mathcal L^1\{D(x,y)+f(x):x\in E\}=0\}\le d-a.
```

Indeed if the exceptional set had larger dimension, a compact subset would support a t-Frostman probability with t>d−a, and a source Frostman probability with s>d−t gives the contradiction. The exceptional set is Borel by Hausdorff continuity of the compact images and upper semicontinuity of their length. Likewise for 0<α≤1 the set of pins in N with image dimension <α has dimension at most d−1+α−a whenever this number is nonnegative. To see this first use rational β<α for the closed inequality dim_H≤β, and approach α. The relevant dimensions are Borel by the countable finite interval cover criterion. When d−1+α−a<0 no such pin can occur for f=0: for one pin the preimage of a set of radii of dimension <α has dimension at most d−1+α by polar coordinates. For a general f any nonempty exceptional set could still be zero dimensional in this last regime, so the argument using positive-exponent pin laws yields the upper bound max(0,d−1+α−a).

In particular for the ordinary distance, if a>d/2 and the compact set E itself meets some smooth hypersurface in dimension >d−a, a pin in E gives positive length even when neither the whole source nor the pin subset satisfies any upper box regularity. More generally an obstruction to pinned positive length in a local chart must meet **every** smooth hypersurface in dimension ≤d−a. This does not prove the assertion for arbitrary sets avoiding these intersections.
