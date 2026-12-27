# Exact point of failure of a naive general-curvature extension of the three-dimensional maximal estimate

This note concerns only the maximal pinned Fourier argument, not the positive-length unpinned theorem. The transfer of [geodesic.md](geodesic.md) does not require either of the additional estimates below.

Write T(x,z;y)=d_xD(x,y)z, U=−∇_y T, H=∇²_y T in ordinary local coordinates. Write V_y(x) for the initial velocity of the directed joining trajectory at y in the orientation y→x, using the corresponding reversed metric when necessary. The mixed rank and eikonal identities give
 U(x,z;y)·V_y(x)=0
and the map z↦(U,T) has a uniformly bounded left inverse on its range. Thus, when frequencies from x,z and x′,z′ agree to accuracy h, with |U|≥η,
 |U(x,z;y)·V_y(x′)|/|U| ≤ C h/η.
For the nonlinear history calculation the same statement applies with h enlarged by O(lL) when transferring from a centre to the actual pin, with L=|x−x′|+|z−z′| and pin radius l. This improvement over O(l) follows from smoothness in the source labels.

A quantitative sufficient criterion is the following, with all constants allowed a subpower loss. For every displacement family as in spectrum.md restrict to labels of size at least η and to good pairs. After a further discard of power-small mass in η, require |U|≥η^C. It suffices to have, on this first-label restriction,

```math
 \int \mu\{x': |U(x,z;y)\cdot V_y(x')|\le h |U(x,z;y)|\}
                d\mu(x)\,d\tau_x(z)\,d\nu(y)
 \lesssim \eta^{-C} h
```

for inverse frequency up to bounded h. Only the first label and the pin are restricted; x′ has the original independent marginal. In addition, on the double restriction at a common pin, require the second singular value of H−H′ to be at least η^C L whenever |U−U′|≤η^{C′} L. For applying the latter condition one needs the same implication on the slightly enlarged cutoffs at the pin centre (equivalently impose robust cutoffs over that microcell). Under these two hypotheses the proof of [high-max.md](../riem/high-max.md) is unchanged. In the local test, integrate the displayed bound against the extra conditional small-ball factor K^{-α} of the second displacement, using the left inverse. In the long test the two-dimensional stationary estimate gains (1+KlL)^{-1}; split by doubled values of max(1/K,lL) and apply the incidence estimate with that enlarged h. The remainder of both tests uses no Euclidean identity beyond those stated here.

There is a concrete geometric distinction from [projective-3.md](projective-3.md). In polar normal coordinates about x write y=exp_x(r e). For Riemannian g the differential of the exponential on transverse variations is a Jacobi matrix J_e(r). Up to signs and isometric identifications, the direction of U is the normalization of (J_e(r)^T)^{-1} z_\perp, and U annihilates the radial velocity at y. Pulling the normal back through the endpoint projection at x involves a second inverse Jacobi factor. Even in parallel frames the expansion
 J_e(r)=r I−r³ R_e/6+O(r⁴)
with R_e the curvature endomorphism gives a radius-dependent direction whenever R_e z_\perp is not parallel to z_\perp. In particular a cap law on e cannot by simple coordinate change be declared a cap law for this last projected normal: the transformation is not a function of e alone. The test in x′ is an exponential surface through y, not a single affine slab in the global coordinates on the source. Uniform closeness to Euclidean at a fixed patch size gives at best a fixed-width error, whereas h in the displayed inequality tends to zero.

There is a second difference in the Hessian calculation. In normal coordinates at y write S=Hess_y D. Differentiating S V=0 in x along z gives, up to the fixed sign for V,
 H V=±S U.
In the flat case S on the perpendicular plane is a scalar multiple of identity. In variable curvature it need not be so, and the compression to U^\perp of H need not annihilate V. This is precisely the step for which the projective formula H e=−U/r in straight coordinates was used. These observations are gaps for the unrestricted curved three-dimensional maximal assertion, not counterexamples to that assertion.
