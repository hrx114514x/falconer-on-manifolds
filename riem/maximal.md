# Complementary scales and a maximal Fourier estimate for irregular pins

Candidate derivation. Let D be a smooth Riemannian or smooth, off the zero section, strongly convex Finsler distance as in the other notes. Directed distances are allowed by using one direction at the source and the reversed one at the pin. Everything below is in a small local patch. No upper box or packing bound on either of the two sets is used.

Suppose the source μ and pin ν are Frostman of exponents s,t>d/2. Put S=d/2 and choose u≤min(s,t,d−1) with u≥S, allowing u=S. The quantitative theorem below uses only a prepared angular cap bound of exponent u. Its main condition is

```math
                 s+\frac{u+1}{u+2}t>d.                                    \tag{1}
```

In the plane u=1, so at equal dimensions the threshold is 6/5. The conclusion is positive Fourier dimension, not positive measure. We obtain the Fourier estimate for one common measure on the source in the plane. In general the conclusion is for nonzero restrictions of the pinned measures.

## 1. Quantitative estimate at one shell

Fix separated compact patches X,Y as in the main proof. For Borel G⊂X×Y suppose both families of opposite angular fibres at **every** pin have the bound R^ε r^u at R^{-1}≤r≤1, R=2^N. The angle is the actual tangent direction of the joining trajectory at the endpoint in question. There are ε,γ>0, independent of frequency selectors and of the measures with fixed Frostman bounds (also allowing the Frostman constants at most R^ε), such that, for every measurable h:Y→[1,2] and scalar factors |a|,|b|≤1,

```math
 \left|\iint e^{iR h(y)D(x,y)}a(x)b(y)d\mu(x)d\nu(y)\right|
     \le R^{-\gamma} + C(\mu\otimes\nu)(G^c).                           \tag{2}
```

The integral does not have a G-cutoff. The proof in fact bounds it by the mass of the complement, plus small class discards and the oscillatory bounds, so C=1 suffices. The requirement that the two measures be probabilities can be relaxed to mass ≤1.

Work by contradiction with losses tending to zero. More explicitly, if (2) fails, take R→∞ with proposed ε and γ tending to zero. Partition μ and the lifted probability η=(y,h(y))_#ν into classes, discarding mass o(R^{-γ}) and using R^{o(1)} classes. By the triangle inequality some product of restricted classes has an integral exceeding its own mass outside G by R^{-o(1)}. Both restricted classes then have mass ≥R^{-o(1)}. Renormalize each; all input losses are still subpower. We continue to denote them by μ and η. Below G is pulled back using y. We obtain a contradiction by showing that the integral on this product is bounded by its mass outside G plus O(R^{-c}) for some c>0 along a subsequence.

The classes can be chosen so that the logarithms to base R of the **inverse** occupied-cell probabilities of the original measures converge uniformly along their members, at depths ⌊aN⌋ for x and joint depths (⌊cN⌋,⌊eN⌋) for (y,h), to deterministic nondecreasing Lipschitz functions m(a), M(c,e). The exponents on x,y,h separately have Lipschitz bounds d,d,1. One construction takes a mesh of step 1/log N for every depth coordinate, records the dyadic mass bin at every mesh cell, discards paths with some recorded or intermediate mass less than R^{−(d+4)}, and also discards paths on which a finer cell has probability smaller than its parent probability divided by the number of subcells times R^{-λ}. The latter discard uses all comparable pairs of depth tuples and λ→0 sufficiently slowly compared with γ, ε and the logarithm of the polynomial count divided by log R. Each fixed pair of depths loses at most R^{-λ}. The number of records is exp(O(log³ N)). Monotonicity fills the mesh gaps. A subsequence on the chosen records gives the stated limits, with m(0)=M(0,0)=0, m(1)≥s and M(1,1)≥t.

For the renormalized classes the upper mass bounds R^{-m+o(1)},R^{-M+o(1)} hold at all occupied cells. Lower bounds may be used on ancestors of retained witnesses: cells with class mass smaller than R^{-λ} times their original mass have total renormalized mass ≤R^{-λ+o(1)} at any fixed depth, using λ tending to zero more slowly than the exponent of the chosen class mass. Also the number of possible occupied cells is bounded by R^{m+o(1)} or R^{M+o(1)} from the original measures. In particular at any *fixed finite list* of depths we may instead call a cell light below R^{-m-δ} or R^{-M-δ}, losing at most R^{-δ+o(1)} class mass for fixed δ>0.

The function M is submodular. For c≤c′ and e≤e′, each occupied parent at (c,e) has at most R^{M(c′,e)−M(c,e)+o(1)} occupied descendants at (c′,e), by the original mass estimates on these meeting cells. The analogous statement holds for (c,e′). A finest cell at (c′,e′) is specified by these two descendants. Counting all possible parents and using mass one and the upper mass bound at the finest depth gives

```math
             M(c,e)+M(c',e')\le M(c',e)+M(c,e').
```


## 2. Choosing two complementary intervals

For almost every c∈(0,1) write α=m′(1−c), β=(d/dc)M(c,c). There are numbers b∈[0,d], l=β−b∈[0,1] at this c such that, uniformly for v∈[c,c+h₀] as h₀ decreases to zero,

```math
\begin{split}
 m(1-c-h_0+w)-m(1-c-h_0)&=\alpha w+o(h_0)\quad(0\le w\le h_0),\\
 M(v,c+h_0)-M(c,c+h_0)&=b(v-c)+o(h_0),\\
 M(c,c+h_0)-M(c,c)&=l h_0+o(h_0).
\end{split}                                                         \tag{3}
```

For the second line take b(c)=sup_{r>c rational} ∂₁M(c,r). The partial derivatives at those fixed rational levels exist simultaneously almost everywhere and decrease in r by submodularity. For each rational r>c+h₀ the integral of ∂₁M(w,r) from c to v bounds the increment from below. The integral of b(w) bounds it from above, first at rational heights decreasing to c+h₀ and then by continuity. At common Lebesgue points of b and the countably many lower bounds this gives the second line with uniform o(h₀) error, by choosing r with ∂₁M(c,r) arbitrarily close to b(c). The third line follows by subtraction, with the Lipschitz bound in the second variable.

Put B(p)=max(min(p,u),p−1). For some such c, at least one of the following two strict inequalities holds:

```math
        \alpha+l+B(b)>d,\qquad B(\alpha)+B(b)>d-1.                    \tag{4}
```

Indeed if neither holds, always α+β≤d+1 by the first. When α>d−1−u, one has B(α)>d−1−u and the second gives B(b)<u, so b<u and α+β≤d. These two regions together imply β≤(d−α)(1+1/(u+1)). Integrate and use the endpoint bounds to contradict (1).

Fix such a c. Write h₀=h>0 in the rest of this proof only for the short interval length, using r for a frequency selector value. Take h so small that a=1−c−h>h, c>h and all errors in (3) are smaller than an arbitrarily small fixed fraction of h times the strict margin. Let K=R^h. Constants in this proof may depend on the chosen interval. Use δ>0 in the light-cell removals much smaller than h times that margin. All losses below denoted K^{O(ε₁)} may be made smaller in exponent than one hundredth of the strict margin after accounting for their fixed constants. Here ε₁ controls the errors in (3) divided by h, δ/h and the small power discards in the following step; original subpower losses are absorbed.

## 3. The projection bounds inside one rectangle

Partition into x-cells at a, and (y,r)-cells at (c,c), calling each product a rectangle. Remove light parents. Within a retained rectangle centre the variables and scale the x displacements by R^a, the (y,r) displacements by R^c. Use the conditional probabilities on the parent cells. The rescaled x law obeys an α-ball estimate down to K^{-1} with loss K^{O(ε₁)} by (3). Each r-bin of relative width K^{-1} has mass ≤K^{-l+O(ε₁)}. Remove light joint cells at (c,c+h) globally. Conditional on one such surviving bin, the rescaled y law obeys a b-ball bound down to K^{-1} with the same type of loss, again by (3). Dyadic rounding and fixed grid enlargements cost constant factors only.

Write (x₀,y₀,r₀) for a centre. The matrix ∂_x∂_yD has rank d−1 and kernels the two tangent lines. Indeed d_x D is the signed Legendre image of a unit tangent direction, constant along the corresponding ray in y, with rank d−1 by local invertibility of the exponential and Legendre maps; the other conclusion follows by transposition. Its nonzero singular values are bounded below. The map

```math
                  L=(r_0 D_{xy},\,d_xD)
```

from (y,r)-increments to x-covectors is surjective, with kernel the y tangent times {0}, since d_xD does not vanish on the x tangent. Therefore the condition that two images by L differ by ≤C/K forces their r coordinates to differ by O(1/K) and their y-difference to lie within O(1/K) of the kernel line. Uniform constants are understood throughout the fixed small product.

For use in the first alternative of (4) we claim an image law under L with mass at most K^{-l-B(b)+O(ε₁)} in every ball of radius C/K, after harmless trimming explained below. For the second alternative, slice into the r-bins. For the y projection transverse to the tangent at the centre the desired mass bound within each bin is K^{-B(b)+O(ε₁)}. For the x projection it is K^{-B(α)+O(ε₁)}. Here projections are Euclidean projections in the coordinate frames.

The terms p−1 in B(p) follow directly by covering a bounded tube with O(K) balls. For the other terms, consider a point on the variable side of such a projection. Average the conditional mass of the width C/K tube through that point over the opposite endpoint **in the full normalized opposite class**, restricting the witness pair to G. The angular cap bound on that section has subpower loss. The direction at the actual pair differs from that of the centres by O(R^{-a}+R^{-c})=o(K^{-1}), uniformly across the rectangle. A comparison displacement of rescaled length ρ in [1/K,1] therefore contributes an angular mass at most R^{o(1)}(Kρ)^{-u}. Summing annuli against the corresponding conditional p-ball bound, plus the innermost ball, yields at most K^{-min(p,u)+O(ε₁)}. For y as variable perform this using its own conditional law in the r-bin. The x comparison uses its parent-cell law and needs no conditioning on r. In each case the comparison law depends on the variable and its cells alone, not on the opposite endpoint: use the actual tangent at the witness pair for this average and enlarge the width by a fixed factor. This is why averaging over the full opposite class is legal. The cap bound on G is needed only in these estimates.

By Markov one can discard an additional pair mass O(K^{-ε₁}) on G and obtain both claimed tube bounds at the witness points, increasing the exponent loss by a fixed multiple of ε₁. Integrate with the original class weights. In each rectangle keep the two individual projections of the surviving witnesses, in the sliced case doing this separately for each r-bin. Equivalently keep all points whose own tube test at the centre direction passes with the enlarged tolerance, a Borel condition. This uses independent restrictions in the two factors; no deletion depending jointly on the two variables is inserted inside an oscillatory integral. Every removed pair is either outside G, in a light cell, or one of the power-small exceptional pairs just bounded. For any ball meeting a retained projection, enlarge about its witness. This proves the claimed bounds, including the bound for L by summing over O(1) nearby r-bins and applying their mass bound.

## 4. Cancellation

After removing factors in the phase depending on just one side, Taylor's formula on the rectangle leaves

```math
       K X\cdot L(Y,T) + O(K(R^{-a}+R^{-c})),
```

where X,Y,T are the rescaled displacements of x,y,r. The error follows by integrating the mixed derivative twice. It is power-small. In the second alternative we can fix the r-increment at its bin centre inside this expression. To justify a bounded rather than vanishing phase variation within that bin, absorb the residual factor exp(i X·d_xD\,U) with U=K(T−T_{\rm bin}) into an absolutely summable expansion of separated factors of modulus at most one, by the power series on bounded sets. The fixed term in T is an x multiplier. The remaining bilinear phase is nondegenerate on the two (d−1)-dimensional projected coordinate spaces, with uniform bounds on the matrix and its inverse.

For two bounded measures with unit-scale support and ball masses ≤K^{-p_i+O(ε₁)} at radius 1/K, a nondegenerate bilinear exponential integral at frequency K in dimension n with arbitrary separate bounded multipliers is

```math
             O(K^{(n-p_1-p_2)/2+O(\varepsilon _1)}).
```

For example the Fourier transform of the first weighted measure on the relevant bounded multiple of the radius-K ball has squared L² integral O(K^{n-p_1+O(ε₁)}) by a smooth majorant. Reproduce it by convolution with a Schwartz kernel at unit scale since the spatial support is bounded. By Cauchy–Schwarz the square is controlled by convolution of its square against the absolute kernel times a constant. Integrating against the dilated second measure costs K^{-p_2+O(ε₁)} on the main ball, with a negligible tail after enlarging that ball. This proves the estimate, and pushing forward bounded weights preserves domination by the unweighted projected laws.

Use n=d with exponents α and l+B(b) in the first alternative, and n=d−1 with B(α),B(b) in the second. Both give power savings in their respective cases by (4). Summing with the parent probabilities, also with bin probabilities in the second case, keeps the power saving. This contradicts the selected excess over the mass outside G, proving (2).

## 5. Pinned consequence

When the full product admits such a cap preparation after power-small deletions, duality and a measurable choice of frequency in each shell in (2) give a power bound on the integral over pins of the shell supremum of the absolute Fourier transform of the pinned probability. Use rational frequencies and continuity for the selection. Thus almost every pin sees power Fourier decay by Markov and Borel–Cantelli. In particular this works for separated planar patches under 3s/2+t>3 with both exponents >1, by the all-product bootstrap with u=1.

For the general d-dimensional application with u=S, use the same preparation as main.md. When grids for Γ_N are needed, apply the proof to rectangles: partition the first side into ≤R^ξ cells on which the surviving opposite section is constant. On each such rectangle the missing mass is measured relative to that rectangle, and sums to just the deletion from Γ_N to G_N. To justify the error term, discard rectangles of mass <R^{-2ξ}, losing ≤R^{-ξ} overall, normalize the other rectangles, and choose 2ξ smaller than the permissible exponent loss ε in (2) (leaving slack for the original cap bound). Thus the supremum estimate holds for the restricted pinned measures on the fixed Γ by the power approximation in product measure. Use countably many limits to cover almost all pairs in the diffuse case. In the tangent case the mixed rank argument of main.md yields the averaged pinned squared L² Fourier bound O(R^{k+1-s-t}), as in [pinned.md §5](../geo_radial/pinned.md). The shell supremum is then controlled by a power after slightly enlarging the shell, since the transforms have bounded first derivative and a peak of height h persists on an interval of length ≳h. The transverse case already gives the cap preparation without a coarse grid.

On a compact local source and pin set with the stated dimensions one may take Frostman exponents close to those dimensions. In particular if d=2 and dim_H E>6/5, some x in E has a pinned distance set of positive Fourier dimension. For the small patch statements one obtains this conclusion almost everywhere for the chosen Frostman pin law, since a positive-mass source restriction gives a nonzero measure supported on the corresponding pinned set. No claim about a zero-length set acquiring positive length is made.
