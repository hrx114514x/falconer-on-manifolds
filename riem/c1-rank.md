# A complementary-scale rank estimate on C¹ patches

The smooth hypersurface in [hypersurface-pins.md](hypersurface-pins.md) can be replaced by a **C¹** hypersurface. In particular a pin law may be singular with respect to area on this C¹ hypersurface. The proof below gives a more general oscillatory estimate. Its two principles are to use a large **fixed** mesh ratio at every step, chosen before restricting the chart, and to take derivatives for transporting the sums in the **ambient space**, never on a C¹ parametrization. Compare the complementary grids in [butterfly.md](../geo_radial/butterfly.md).

## Estimate

Let X:U⊂ℝ^m→ℝ^M and Y:V⊂ℝ^n→ℝ^N be C¹ maps, Φ smooth near their product, and

```math
                  P(u,v)=\Phi(X(u),Y(v)).
```

If the matrix X′(u)^T Φ_{XY} Y′(v) has rank ≥r at a given pair, then for every ε>0 on a sufficiently small parameter product about that pair, all B≥1 and all finite s- and t-Frostman measures α,β in the respective parameter variables,

```math
 \int\left|\int e^{iB P(u,v)}a(u)d\alpha(u)\right|^2d\beta(v)
       \lesssim_\epsilon B^{m+n-r-s-t+\epsilon}\|a\|_{L^2(\alpha)}^2.    \tag{1}
```

The constants may depend on the ball bounds. Only the mixed matrix at a single pair, the continuity of the first derivatives and finitely many ambient smooth bounds are needed. The neighbourhood can shrink with ε.

**Complementary boxes.** Work on fixed initial cubes in U,V, of side lengths h,k respectively, small enough for the bounds below. Assume B h k≥1; smaller B cost a fixed constant. Choose a large integer L, and the integer J≥0 with L^J≤B h k<L^{J+1}. If necessary subdivide the V root into equal cubes with side k′=k/q where q=ceil(B h k/L^J), so there are ≤L^n roots and

```math
                       1/2\le B h k'/L^J\le 1 .
```

This one-time loss is independent of B. Use the L-adic grids on an initial U cube and any one V root. At depth j on the first side use depth J−j on the second. For a complementary pair A,C, denote the parameter centres by u_A,v_C and write X_A=X(u_A), Y_C=Y(v_C). Give the partial sum

```math
       F_{A,C}(y)=\int_A e^{iB(\Phi(X(u),y)-\Phi(X_A,y))}
                           a(u)\,d\alpha(u)
```

the C^p norm in the **ambient** y variable on a box of radius K·side(C) around Y_C, scaling derivatives by side(C). Choose a fixed K larger than four times the coordinate Lipschitz bound, including the dimensional factor. Each child's enlarged ambient box lies inside its parent's. We can choose the original patches sufficiently small for these boxes and corresponding X enlargements to lie in the smooth domain. Take p>2(M+N+m+n)+10. Square-sum these norms over complementary pairs.

At j=J the norm is bounded by a constant times (∑_A (∫_A |a|dα)^2)^{1/2}, since B·side(A)·side(C)≤1 bounds all scaled ambient derivatives of the normalized phase. By Cauchy and the Frostman bound this costs O_L(B^{-s/2})‖a‖₂. At j=0 the L²(β) norm of the full integral is bounded by O_L(B^{-t/2}) times the square-sum norm, using the mass of each final C and restoring the unit modulus factor. Constants at these two endpoints can depend on the fixed root sizes and L.

**One step.** Pair a first-side parent A and a second-side parent C with B·side(A)·side(C) in [L/2,L]. Each has L^m or L^n children A_i,C_j. Put x_i=X_{A_i}, y_j=Y_{C_j}. The sampled matrix

```math
                             T_{ji}=e^{iB\Phi(x_i,y_j)}
```

has norm ≤C L^{(m+n-r)/2} on unweighted Euclidean vectors. Here and in the step below C is independent of L and of the small neighbourhood chosen after L. To see this, subtract the pure row and column phases based at the two parent centres. By integrating the continuous mixed matrix in parameter coordinates the remaining exponent differs from the constant central bilinear form on the child grid by at most C L η, where η bounds the oscillation of the mixed matrix from its value at the original pair. The error matrix costs ≤C L^{1+(m+n)/2}η, so choose η≤L^{-1-r/2} by shrinking the original patches. For the bilinear form fix all complementary coordinates to an invertible r×r minor. The r-dimensional grid matrix then has norm ≤C L^{r/2}. Indeed smoothly enlarge the output grid and square the matrix. For an input grid-index difference b, the resulting kernel is bounded by

```math
                C_D L^r \sum_{z\in\mathbb Z^r}(1+|H b-2\pi L z|)^{-D},
```

by Poisson summation, where H is the transpose of the fixed minor times a factor in [1/2,1]. The row sum is O(L^r) by the lower singular bound, since |b|=O(L) allows only boundedly many nearby translates and the others have a summable tail. Schur gives the claimed norm. The remaining L^{m-r} input and L^{n-r} output groups cost at most the square root of their product, as desired.

For transport to the enlarged output boxes use

```math
 F_{A,C_j}(y)=\sum_i e^{iB(\Phi(x_i,y)-\Phi(X_A,y))}F_{A_i,C}(y).
```

On y=y_j+side(C_j)z remove the phase at y_j, leaving T up to unit row factors. The remaining exponential has uniformly bounded derivatives of all required orders in z and in the **ambient** normalized x_i positions (x_i−X_A)/side(A), since B·side(A)·side(C_j)≤1. After smooth extension it and its z derivatives have absolutely summable Fourier series in those ambient positions, with coefficient bounds uniform in j and z. Each term is a bounded row multiplier times a column multiplier of T. For derivatives of F_{A_i,C} of order b≤p−N−1, expand those derivatives in the normalized ambient y box of C. Using a bounded C^p extension from a cube followed by smooth cutoff, the Fourier coefficients are bounded by C(1+|h|)^{-N-1}‖F_{A_i,C}‖, which is summable. The point of evaluation may depend separately on each row. For higher b, the change from parent to child contributes L^{-b}, so even the entrywise matrix bound L^{(m+n)/2} suffices. The same argument covers order zero and all Leibniz terms. Taking the supremum for each row separately and summing over the finitely many derivatives now gives a step norm at most C₀ L^{(m+n-r)/2}. The constants depend on fixed ambient bounds, the central minor, dimensions and a bound for the first derivatives of X,Y, independently of L. These bounds can all be fixed on an initial chart before L is chosen.

Different parent pairs have disjoint input and output index blocks, so this step bound holds for the global square-sum norm. Iterate J times and use the endpoint bounds. Choose L large enough that 2 log_L C₀<ε, then choose the small neighbourhood. This proves (1). □

## Pinned consequence

Repeat [hypersurface-pins.md](hypersurface-pins.md) with a pin law carried by countably many C¹ patches of positive codimension. In the decomposition use minimum **C¹** patch dimension on both sides. The implicit function arguments apply without change, since the restrictions of the smooth incidence functions to C¹ patches are C¹ and regular zeros give smaller C¹ patches. For the cone S_y=exp_y(T_yN) the tangent plane is held fixed at each given y, so S_y remains smooth off y. The rank calculation needs only first derivatives of the two parametrizations.

For (1) of that note lift the source by X(u)=(x(u),f(x(u))) and the output by Y(v,τ)=(y(v),τ), with smooth ambient phase

```math
                 \Phi((x,h),(y,\tau))=\tau(D(x,y)+h).
```

Here τ ranges over a fixed compact annulus, the second parameter dimension is l+1 and its measure has exponent t+1. The mixed rank is the rank used there. Cover by countably many smaller products (including τ); by local rank continuity and compactness of the annulus one can choose a common spatial neighbourhood at each spatial pair for finitely many τ patches. Restoring dz=B dτ in (1) yields upper bound O_ε(B^{d−s−t+ε}). This arbitrarily small loss leaves all strict conclusions unchanged. For simultaneous Sobolev exponents one can apply the argument separately to a countable increasing sequence of exponents, with a countable cover for each exponent. For a single fixed product around a rank pair, one may also shrink it first so the same minor is bounded below throughout its closure and use finitely many sufficiently small subproducts for each ε. Cauchy over this finite decomposition affects only constants.

In particular the exceptional pin dimension bound d−dim_H E holds on **each C¹ hypersurface** for compact sources of dimension >1 in the chart. This includes any countable union of C¹ hypersurfaces, without assuming area absolute continuity of the pin measure. No claim for arbitrary Lipschitz graphs on their sets of nondifferentiability is needed.
