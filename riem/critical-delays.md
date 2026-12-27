# Lower-dimensional estimates with unit Lipschitz endpoint functions

In a small smooth reversible chart as in [main.md](main.md), let μ,ν be finite s-Frostman measures with (d−1)/2<s≤d/2. Let f,g have Lipschitz constant at most one on the respective supports for the local distance D. Put Q(x,y)=D(x,y)+f(x)+g(y).

For d≥3 the proposed bound is

```math
              \dim_H Q(P)\ge 2s-d+1
```

for every Borel relation P of positive product mass. For d=2 the same estimate holds if P has positive mass off the squares of geodesics each charged by both measures. These geodesics form an at most countable family in the small chart. The additional hypothesis matters by [the planar example](planar-failure.md).

Consequently in d≥3 the full delayed distance set has dimension one for a compact set E of dimension d/2, by applying the estimate to Frostman measures with exponents increasing to d/2. In d=2 this conclusion still holds if E has dimension one and its intersection with every short geodesic has dimension bounded by a common number smaller than one. All statements allow any local Riemannian metric or smooth strongly convex reversible Finsler metric. The case of positive length when s>d/2 is in [unit-metric.md](unit-metric.md).

**Proof.** Fix 0<t<2s−d+1. There are two different integers in the argument:

```math
 k=\lceil d/2\rceil,\qquad m=\lfloor d/2\rfloor+1 .
```

The dimension of a radial plate is k, and the simplex dimension in the ambient supporting-covector argument is m. In particular they differ for even d. We have s>k−1. Use the patch decomposition and the alternatives of [critical.md](critical.md). The geodesics charged by a fixed nonatomic probability in the planar chart are countable because any two distinct maximal local geodesics have intersection containing at most one point (take the common larger strongly convex ball sufficiently small, and geodesics extended through the chart in that ball). Thus they are disjoint modulo null sets. If one side lies on a smooth curve and its ray to the other side is tangent, the latter endpoint lies on the tangent geodesic. Fubini first restricts the geodesic to these countably many charged ones, then the other endpoint must charge the same geodesic for this relation to have positive mass. This excludes the double-tangent alternative for the stated planar case.

**Prepared pairs.** Choose (d−1+t)/2<u<u′<s. Both u>m−2 and u>d−m hold. As in critical.md, find a positive part Γ of P on separated patches with angular cap bounds O(h^u) at both ends at every scale. In the closed-unit tests of [unit.md](unit.md) §1 substitute m for the simplex dimension and u for the required cap dimension. Take τ>0 with d−m+(m+1)τ<u. The two discard costs are O(b^τ) and O(b^{τ(u−m+2)/2}) at cutoff width b. The packing contradiction has exponent u+m−(m+1)τ>d. This gives a power-small cost for all unit masks. Use the metric versions of the tests.

With β₀=d−2u, θ=1−β₀>t, the scalar projection estimate at frequency B in unit.md (5) now costs B^{β₀}, since B^{1−u} from angular volume is multiplied by B^{d−1−u} from angular reproduction. The scalar threshold has factor 2^{-θ(h−p)} for an interval [p,h], and the stability error of size 2^{−(h−p)} times the original noise allowance still fits. Use the two normalizations and the relation d−1+θ=2u from critical.md. In the far step the extra length ratios and neighbour counts of unit.md §4 cost fixed powers of b^{-1} per transition, including when the smaller length sets the new spatial depth. Taking b=2^{-ceil(εN)} with ε sufficiently small after κ,σ, these contribute O_d(ε/σ+ε/κ) to the final exponent. Retaining all extra tests through the upper end of the base keeps the positive approximants decreasing for that N. Their root weight is the unshifted D^{−(d−1)/2}; the scalar itself is Q. The mask failures on Γ sum over N, giving a fixed compact K⊂Γ of positive mass, retained for every large N. The frequency block comparison of critical.md bounds the squared Fourier integral of the weighted image of K up to 2^{N−1} by

```math
       O(2^{N(\beta_0+O_d(\kappa+\sigma/\kappa+\epsilon/\sigma+\epsilon/\kappa)+o(1))}).
```

Choose the parameters so that the exponent is less than 1−t. This proves finite t-energy.

**Double tangencies with k≥2.** On one positive local product with the mixed rank of main.md §2, use the cutoff T_N and source masks A_N of unit-metric.md. In the k-dimensional packing use simplex dimension k, angular exponent p=s−1>k−2, and (k+1)τ<p. The supported directions in the O(b^6) tube of the tangent sphere have cap bound O(h^p) for h≥b by the ambient ball bound. This makes the cost of A_N on exact double tangencies summable in N. On these tangencies T_N=1. Therefore choose a fixed compact positive K⊂P there retained by every T_N A_N with N large. Denote its unweighted image by λ and the images with weights T_N A_N on the entire local product by Z_N^*. Thus λ≤Z_N^*.

Here the sign of k+1−2s can change. Use *all* dyadic frequency shells 1≤B≤R=2^N with this same mask. The kernel estimate of unit-metric.md applies with B replacing R and the same b, since the lower separation required now is C b^{-2}/B ≥ C b^{-2}/R, so all its necessary tests are present. If that separation exceeds the source cube size only the trivial near estimate is used. The source integral after squaring and integrating over pin volume and the normalized frequency has bound b^{-C_d}R^{o(1)}B^{-s}. The pin output can be reproduced at spatial bandwidth B b^{-C} with negligible tail: its derivatives of order j cost O_j(B^j b^{-C₀j}R^{o(1)}) for fixed C₀, and the pin-only delay has been removed by Cauchy–Schwarz. Choosing C>C₀+2 and integrating a fixed sufficiently large number of times bounds that tail in supremum by O(B^{-d}b^d), using the nonstationary Fourier phase beyond the enlarged bandwidth. In fact each integration there costs O_j(b^{-C₀}/|ξ|) since the phase gradient has size comparable to |ξ|. Reproduction against the pin measure costs at most (B b^{-C})^{k−s} in squared norm. Restoring the frequency length gives

```math
          \int_{B/2\le|r|\le 2B}|\widehat{Z_N^*}(r)|^2dr
              \lesssim b^{-C_d} R^{o(1)} B^{k+1-2s}.
```

Here one may first restrict the s exponent to s≤k, as already true in the range in question. The source and pin coordinates of dimension k exist irrespective of the parity of d.

Use the nonnegative inverse triangular window as in critical.md. By λ≤Z_N^*,

```math
 \int_{|r|\le R/2}|\widehat\lambda(r)|^2dr
 \lesssim 1+ b^{-C_d}R^{o(1)}(N+1)R^{\max(0,k+1-2s)} .
```

Since k≤d−1 and 2s≤d, the last power is at most d−2s<1−t. Choose ε sufficiently small and sum to obtain finite t-energy. This proves the remaining case. □
