# Smooth conjugate loci at every dimension, with a dimension conclusion

The infinite-order degeneracies omitted in [conjugate-pins.md §5](conjugate-pins.md) still admit a quantitative dimension estimate. Let D be the distance of a complete smooth Riemannian or strongly convex reversible Finsler manifold. With μ,ν of ball exponents s,t>0, consider an incidence relation of pairs joined by some minimizing geodesic with corank c≥1 at its endpoint. For ν-almost every pin y, **every positive μ-mass subset of that section** has distance image of dimension at least

```math
                              \min(1,s+t-d+c)                         \tag{1}
```

when the right side is positive.

In particular for two remote compact sets of dimension at least d/2 on a complete connected smooth manifold their set of distances has dimension one, with no analytic qualification. Use the nonconjugate part of [long-branches.md](long-branches.md) on a positive product part where available, and (1) on the rest; take equal Frostman exponents increasing to d/2. A lower bound 2s−d+1 follows likewise on all positive relations of two s-Frostman laws for (d−1)/2<s≤d/2. The argument below gives no automatic positive length at exponent one.

## 1. Rank patches with flat errors

Use the notation of conjugate-pins.md and view the smooth maps X,Y from the initial-data space to the two endpoint spaces, with Y(y,p)=y. Write L=(X,Y). Decompose this domain into countably many compact pieces contained in smooth coordinate patches U, of possibly different dimensions. On each piece the three ranks

```math
             r=\operatorname{rank}DL|_U,\quad
             a=\operatorname{rank}DX|_U,\quad b=\operatorname{rank}DY|_U
```

are constant, and all minors one larger than the indicated ranks vanish **to all orders** in U at the points of the piece. The ranks here concern the restriction to U, not the ambient endpoint differential. Also fix the ambient corank c of D_pX. Only c≥1 is needed.

Indeed first group by the three ranks on the present patch. At a point where any of the larger minors has a nonzero derivative of finite order, use a derivative of one lower order with nonvanishing gradient to place the point on a smaller smooth hypersurface. Run over the choices of derivative, local implicit patches and ranks, restarting the tests on these lower-dimensional patches. Dimension drops in every restart. The remaining points already have the stated flatness. The equality and nonvanishing conditions used to collect final pieces are closed and open conditions on coordinate patches, countably many closed derivative conditions and finitely many open conditions per choice of minors. They admit a countable compact exhaustion. Restrict also to data realizing the distance, a closed equality off the diagonal. Overlaps are harmless.

At a central datum put

```math
    T=\operatorname{im}DL|_U,\qquad
    T_X=\{v:(v,0)\in T\},\quad T_Y=\{w:(0,w)\in T\}.
```

Their dimensions are m=r−b and l=r−a. Choose b independent coordinates w of Y, then m coordinates z of X completing them to independent rows of DL. Complete these to local coordinates (z,w,h) in U. In these coordinates all component derivatives of L in h are flat on the piece. This follows by adjoining a derivative column and a component row to the identity minor on (z,w); flatness survives smooth changes of coordinates by the chain rule and the formula for minors of a product. In the same way all derivatives in z of the unselected Y components are flat there by the rank b test. The vectors D_z X thus span T_X at each datum of the piece. Make a second choice of coordinates by interchanging X,Y for the corresponding description of T_Y. Work on small compact boxes in both charts with fixed enlargements.

## 2. A smooth action with the correct first variation in all ambient directions

For fixed h use the lift at the selected coordinates z=z(x), w=w(y) to evaluate X_h,Y_h,Q_h,p_h,H_h; these subscripts here denote evaluation at (z,w,h). Define on a full endpoint product the smooth scalar

```math
 S_h(x,y)=H_h+Q_h\cdot(x-X_h)-p_h\cdot(y-Y_h).
```

For any initial datum in this fixed-h sheet, the spatial differential of S_h at its endpoints is exactly (Q_h,−p_h). In fact dH=Q·dX−p·dY cancels the other first-order terms. The two correction terms matter even though they vanish at incidence.

At the central point differentiate the pin part of this gradient along the z variables of the sheet. The y displacement is zero to first order there. The resulting mixed form on T_X×T_Y is therefore the restriction of −D_z p to T_Y after identifying z with T_X. The symplectic argument of conjugate-pins.md §3 applies: every vector (0,w) of T with w∈T_Y has an initial lift with endpoint X variation zero. The kernel K of D_p X thus annihilates T_Y. Meanwhile D_z p is injective and its image avoids K, since D_pX D_zp=D_zX at that point. Consequently

```math
                   \operatorname{rank} S_{h,xy}|_{T_X\times T_Y}
                       \ge m+l-d+c .                                   \tag{2}
```

This rank calculation was at the central datum only. An exhibiting minor remains bounded below on a full neighbourhood when h, x, y and the two tangent frames vary sufficiently little, independently. Localize all the initial data and charts to ensure this. When the lower bound is nonpositive use rank zero. A positive-mass relation in the range s+t>d−c will in fact have m≥s and l≥t below.

## 3. Fixed anchors for the two marginals

Let P be the image of one such compact piece. It is compact. Up to product measure zero it can be covered by countably many restrictions of the form

```math
                    P\cap(P^{y_*}\times P_{x_*}),
```

where P^{y_*} is the source section at one fixed pin and P_{x_*} the pin section at one fixed source point, in the same piece. Indeed choose a sequence of pins sampled independently from the normalized pin law. For almost every x with positive pin-section mass a member of this sequence meets that section, by Fubini and the probability of perpetual failure being zero. Fix a successful sequence, do the same in reverse, and take the countable product of the two sequences. This step permits the source and pin approximations to be chosen **independently**.

Fix one restriction. For each dyadic B and any δ>0 cover the h box by a B^{-δ} grid. In the first anchored section w is fixed by y_*. Each x there lies within C_δ B^{-3} of one of O(B^{δ dim U}) smooth m-graphs

```math
                        z\longmapsto X(z,w(y_*),h_i).
```

The selected z coordinates are precisely z. This follows from Taylor in h to order J>3/δ at the actual datum, by the flatness in §1. The second coordinate system gives the reverse independent cover of P_{x_*} by smooth l-graphs, with the same bound on the count. Tangent frames are close to the central T_X,T_Y by the choice of small charts. All graph bounds of fixed orders are uniform. In particular a positive-mass anchored section forces s≤m by covering these graphs at scale B^{-1}, applying the ball bound, and sending δ to zero. Likewise t≤l. Measurably partition each anchored section by its first covering graph. Move its points to that graph keeping the selected coordinates. The coordinate laws on the graphs have the original ball bounds down to scale B^{-1} up to fixed factors, since the graphs are uniformly Lipschitz and the displacements are O_δ(B^{-3}).

For any true pair in P also approximate its action by some S_{h_i}(x,y) on the **third**, independent grid for the full lifted pair. Both endpoints on this sheet are within O_δ(B^{-3}) of the true endpoints by flatness of L in h. The same is true of H by the action identity along h, or by Taylor using flatness of its h derivative. The correction terms in S are then of this order as well. Thus S_{h_i} evaluated on the two moved points differs from D(x,y)^2/2 by O_δ(B^{-3}), since its derivatives are bounded. No regularity of the choices of h across pairs is required.

## 4. Positive comparison on each scale

Write λ_y for the image by D²/2 of the restricted source section at y. Convolve it with B ψ(B·), where ψ is a bounded, compactly supported nonnegative smooth function ≥1 on [−1,1]. On each pin piece the convolution is bounded pointwise by a constant times the sum, over all source graph pieces and all third-grid labels, of convolutions of the **whole** corresponding projected source laws pushed forward by S_{h_i} at the moved pin. Use for the latter a nonnegative squared-sinc kernel at scale B bounded below by one on the enlarged support window and with Fourier support in [−C B,C B]. The uniform action approximation justifies the comparison. It is not necessary to push forward an incidence indicator under the model phase.

For each such product (2) holds with uniform minor bounds. For 1≤R≤C B dyadic, [hypersurface-pins.md (1)](hypersurface-pins.md) applied to the smooth model phase in the graph variables, using only its mixed minor of rank r₀≥m+l−d+c, gives integrated pinned squared shell bound

```math
                     O(R^{m+l+1-r_0-s-t})\le O(R^{d+1-c-s-t}).
```

The proof needs ball control only down to O(1/R), available here by the B^{-1} bounds, with a fixed-factor loss for R near C B. All derivative, chart and minor constants are uniform over labels. The same bound for coordinate laws with this finite-scale hypothesis follows directly from the near-diagonal kernel and pin convolution estimates there. Integrate in the original pin variable by its pushforward to the appropriate graph coordinate. Summation over shells, Plancherel, the triangle inequality in the model sum and summation over pin pieces give

```math
       \int\|B\psi(B\cdot)*\lambda_y\|_2^2d\nu(y)
           \lesssim_\delta (1+\log B) B^{\max(0,d+1-c-s-t)+C_d\delta}.
```

Here C_d is fixed since dim U≤2d. In particular the averaged λ_y pair mass at scalar difference ≤1/B is bounded by a constant times this quantity divided by B, by the positive overlap of the convolution kernels on that window. For any α<min(1,s+t−d+c) choose δ so that summing these pair masses with weights B^α converges. This proves finite α-energy for almost every pin on each fixed restriction. Countably many restrictions suffice, and a positive section subset contains a positive part of one. Returning to D off the diagonal proves (1). □

The scale-dependent number of graph labels is not uniformly bounded, even though its exponent can be arbitrarily small. The comparison gives a dimension conclusion at exponent one. It does not prove a bounded L² norm or absolute continuity on all the residual smooth branches.
