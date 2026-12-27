# One extra independent column from the band frequency

This strengthens the even-dimensional asymmetric conclusion of [pins.md](pins.md). The improved sufficient condition, for d even, d≥6 and δ=dim_H E−d/2>0, is

```math
           \delta^2+(3+(d/2-1)/2)\delta>\tfrac12.
```

Under this condition the zero-Fourier-dimension exceptional set of pins has Hausdorff dimension at most max(d/2−1,d−dim_H E). The unconditional equal-set threshold in all dimensions is unchanged.

Use the notation of pins.md §IV and [vertical.md](../geo_radial/vertical.md). Only r=S−1 requires an improvement. On the high bands integrate in the Fourier variable τ of ψ on its fixed compact annulus instead of fixing it in advance. Attach this additional coordinate to the z side. Its measure is absolutely continuous with bounded density and can be given a bounded weight incorporating its sign. The phase is now τX(z,x′)/D at frequency MD, in the rescaled variables of vertical.md (6). In the high-band integral the absolute values bounding the dyadic Fourier pieces are taken *after* integration in τ, so this is permitted. The first-label tests depend on z but not on x′ or τ. The second-label cone and spatial restrictions are independent of z and τ. Purely separate phase factors cause no problem. The band kernel in this step is simply M times a Fourier integral with phase MτX; no earlier τ-dependent approximation is needed.

The following are the two blocks used in the complementary tree norm of [butterfly.md](../geo_radial/butterfly.md).

For the unrestricted **early** part of the x′ variable, namely spatial depths w to a when w<a, the mixed rank may be taken to be r+1 instead of r. To see this freeze the variables at a central point in the small enlargement, using the nondegeneracy and subdivisions of vertical.md §3. Let N denote the r-dimensional unexposed space. Before changing coordinates the leading mixed derivative takes the r vertical input directions, up to a uniformly bounded invertible change, to

```math
             \frac{\tau}{|P_{e^\perp}z|}(I-ee^T-nn^T)N
```

with n the unit normalization of the projection of z onto the orthogonal complement of e. The extra input derivative in τ gives the vector n, up to O(λη^{-C}) in those coordinates. Thus the images have joint lower singular value at least a fixed power of η: the first r directions have that bound already and are orthogonal to n. More precisely in the coordinates (6) the output restriction to the r vertical columns remains invertible, and by taking the Schur complement some one extra horizontal output column gives a nonsingular (r+1)-minor with a polynomial lower bound, since all the output columns form a well-conditioned basis. Choose it on sufficiently small pieces and keep it fixed within each such piece; its loss and the piece count are fixed powers of η^{-1}. On the later x′ intervals use the original r columns, keeping τ as a horizontal input variable. No augmented minor is needed in that region.

Here is the accounting, including τ in the same dyadic grid as the first variable. Write p=v−w and b=(a−w)_+. On the length b of early intervals the local sampled norm at scale ratio L is at most

```math
       L^{(r+1)/2} L^{(d-r-1)/2}=L^{d/2}
```

up to the losses of the tree estimate, by fixing the remaining unrestricted output columns and summing their squares. The horizontal coordinates on the first side already have subpower child count. On the other length p−b the norm is at most $L^{r/2} L^{1/2}$, the extra factor for summation over the unrestricted τ children by Cauchy–Schwarz. All other projected counts are unchanged. The proof of the tree transfer operates on full cell indices, so the coordinate chosen as the extra output column may be used on just the first group of intervals. The differing ambient dimensions d+1 and d merely require taking the derivative budget above 2(d+1)+2. The final-cell mass at the input is smaller by the factor $R^{-p}$ from τ integration, and its total mass is bounded by a fixed multiple of the previous one. Thus the net improvement in the bound is the factor

```math
               R^{(p-b)/2}R^{-p/2}=R^{-b/2}.
```

The fixed losses from the finitely many small pieces and uncovered scales are chosen as in the original argument.

Replace 2G of vertical.md (7) by 2G+b. Write s=S+δ′ slightly below the source dimension, so r=S−1, s−r=1+δ′ and the displayed hypothesis also holds for δ′. In the high range v>(2+δ′)a, when w≤a we have

```math
 2(G+b/2-v-rw)
 \ \ge\ (r+2\delta')v-[2(d-s)-1]a+(s+d-3r-1)w.
```

The last coefficient is positive. Substitution of v=(2+δ′)a gives the required strict margin precisely when

```math
                 (\delta')^2+(3+r/2)\delta'>1/2 .
```

When w≥a use the original inequality at w=a and w=(v−a)/2 from pins.md. The latter is increasing in v and already positive at v=3a, since here s≥S, r=S−1 and the value at w=a, v=3a is at least (r+1)a. If the high range is empty the intermediate proof alone suffices. This proves the improvement. No estimate on the determinant obtained by adding a frequency to *both* sides of the interaction is assumed.
