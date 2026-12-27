# Pinned densities from complementary branching

Here is a criterion independent of [profile.md](../geo_radial/profile.md). It can succeed arbitrarily close above d/2 **even when both marginal packing dimensions are d** and the two earlier mass tests fail simultaneously. The example below uses just two branching intervals in a cycle. It is not the general pinned conjecture.

Use dyadic cells in two separated root patches. Assume initially that D is smooth on the enlarged product and that

```math
                    x\mapsto (D(x,y),\,d_yD(x,y))
```

has differential of rank d. Assume d_xD≠0. These hold for ordinary distance and the small smooth reversible charts of [main.md](main.md), off the diagonal. In fact the mixed matrix of the latter has as source kernel the radial line, on which the scalar row is nonzero. Shrink the product so that one fixed d-column minor in the output variables (y,τ) of the mixed matrix of τD is invertible throughout, including τ in a compact positive frequency annulus, and that the minor includes the τ-column. Such a minor exists by the nonzero scalar row and extension to a basis. The omitted pin coordinate is denoted by y₀. By compactness use finite subannuli and spatial boxes if necessary.

Let μ,ν be source and pin probabilities. Write m_j(x), n_j(y) for minus the binary logarithms of the respective masses of the level-j cells. At frequency R=2^N take a list

```math
                 0=a_0<a_1<\cdots<a_J=c\le N .
```

There is no nonincreasing-length or half-depth restriction on its blocks. For each [a,b] define

```math
 \begin{split}
 l&=b-a,\qquad M=m_{N-a}-m_{N-b},\quad P=n_b-n_a,\\
 K&=\min_{a\le h\le b}\{n_h-n_a+b-h\},\\
 G(a,b)&=\max\{-l, M+P-dl-K\}.
 \end{split}                                                        \tag{1}
```

In particular G≥max(−l,M−dl,M+P−(d+1)l). Suppose there is a fixed upper bound on J such that almost surely

```math
                 \liminf_N\ \frac1N\max_{\rm lists}\sum G(a,b)>0 .   \tag{2}
```

Then the pinned laws D(·,y)_#μ are absolutely continuous for ν-almost every pin. The statement holds on the source sections satisfying (2) if it is imposed only there. It is enough that J be bounded separately for each such pair.

## Proof of the estimate

First restrict both measures to profile classes. On each let all inverse logarithms be prescribed to accuracy ηN+O(1), using the original laws. We may further restrict to arbitrary submeasures that are restrictions of those classes. Thus for each occupied parent at depth i the number of occupied children at depth j is at most

```math
                      C 2^{m_j-m_i+2\eta N}
```

using the common recorded numbers, and similarly for n. Indeed the original child masses have the indicated lower bound and the original parent mass the corresponding upper bound. This estimate requires no lower bound on the mass after restriction. Write the restricted measures as μ′,ν′.

For a list ending at c start separately in each source cell Q of depth N−c, keeping the whole pin patch. Denote by λ_{y,Q} the pushforward of μ′|_Q, without normalization. For c comparable to N we claim

```math
 \sum_Q\int\|\psi_R*\lambda_{y,Q}\|_1\,d\nu'(y)
 \lesssim_J R^{O_d((J+1)\eta)}2^{-\sum G(a,b)/2}
               + O_H(2^{-Hc}) ,                                    \tag{3}
```

for a smooth bandpass whose multiplier is supported on R/2≤|z|≤2R, with the usual uniform rescaled bounds. Use conjugation for negative z. Consider τ=z/R in a bounded positive annulus as an extra pin coordinate with Lebesgue measure. Its dyadic grid has the same depths as the pin grid. The phase is Φ(x,(y,τ))=τD(x,y). Take τ in finitely many unit or smaller fixed-size roots, with the obvious constant changes.

At a step [a,b] take a source parent A at depth N−b, a pin-frequency parent C at depth a, and their occupied children A_i,C_j at depths N−a,b respectively. Write L=2^{b−a}. The sampled matrix e^{iR Φ(x_i,z_j)} at the child centres has squared Euclidean operator norm at most

```math
 C R^{O(\eta)}
          \min\{2^{M+P+l},\ 2^{dl+K}\}.                               \tag{4}
```

For the first estimate count entries. For the second, group the output rows by the single omitted spatial coordinate y₀ at depth b. Its number of occupied values in C is at most

```math
 C R^{2\eta}\min_{a\le h\le b} 2^{n_h-n_a}\,2^{b-h}.
```

For fixed y₀ the remaining d-dimensional output grid against the d-dimensional input grid has squared operator norm O(L^d) by the mixed minor. Different groups give disjoint output rows, hence their squared norm bounds add.

Here is a justification valid for large L with fixed patches. Rescale each parent to unit size, remove pure row and column phases and divide the remaining exponent by L. The resulting phase has uniformly bounded derivatives of every required order by integrating its mixed derivatives, since R·side(A)·side(C)=L. Its mixed minor remains close to an invertible central matrix on the small products. The continuous operator with smooth enlarged cutoffs has norm O(L^{-d/2}) by squaring, integrating by parts in the output using the lower bound on the gradient difference, and applying Schur. Reproduce its kernel in both variables by smooth convolution at frequency C₀L, with C₀ sufficiently large. The discarded joint Fourier tail is O_H(L^{-H}) in sup norm by nonstationary phase. The convolution from a separated grid of mesh comparable to L^{-1} to volume L² has norm O(L^{d/2}) by summing the Gram kernel. Twice this operation gives the discrete O(L^{d/2}) norm. Subsets of rows and columns can only decrease the norm.

Use the complementary-grid transport of [butterfly.md](../geo_radial/butterfly.md), or [c1-rank.md](c1-rank.md) for the two different dimensions. Explicitly take the partial sums

```math
 F_{A,C}(z)=\int_A e^{iR(\Phi(x,z)-\Phi(x_A,z))}\,d\mu'(x)
```

with the C^p norm in the enlarged, rescaled output box C, p>4d+10. At the step from A_i,C to A,C_j the triangle-free square-sum bound is (4) times a fixed constant in squared norm. Indeed evaluate the central matrix first. The residual exponent between z and z_j has bounded derivatives in normalized x_i and rescaled child z because R·side(A)·side(C_j)=1. Fourier-expand its exponential in normalized x_i, with summable coefficients uniform in the output row. For derivatives of F_{A_i,C} of order ≤p−(d+1)−1 expand likewise in the parent output coordinates, with the same summability. These expansions are bounded row and column multipliers, even when selecting a different evaluation point for each output row. Higher derivatives cost L^{-p+d+1} by rescaling and can use the trivial full matrix bound. Thus one may apply either upper bound from (4), both at least a constant before harmless record errors. Distinct parent blocks have disjoint index sets at each step.

The starting squared norm over the finest source cells in Q is at most C 2^{-m_N+O(ηN)} μ′(Q). At the final pin-frequency depth c use the maximum cell mass C 2^{-n_c-c+O(ηN)}. Consequently

```math
 \int\int_{R/2}^{2R}|\widehat\lambda_{y,Q}(z)|^2dz\,d\nu'(y)
 \lesssim_J R^{1+O_d((J+1)\eta)} 2^{-m_N-n_c-c}\,\mu'(Q)
                 \prod_{[a,b]} 2^{M+P-G(a,b)} .
```

The product telescope leaves exponent m_N−m_{N−c}+n_c−∑G. The image of Q for each pin lies in an interval of length O(2^{c−N}). Apply Cauchy–Schwarz on that interval enlarged by a fixed multiple and in the pin measure, and use the Schwartz tail outside it. The number of occupied Q is at most 2^{m_{N−c}+O(ηN)}. Summing their square-root masses by Cauchy proves (3). This cancellation explains why one can stop the pin list at any c.

For completeness use exactly the coarse recording and monotone-limit argument of [profile.md](../geo_radial/profile.md). On an exhaustion the original profiles are bounded by C(1+j) and increments by d(j−i)+√j at sufficiently large depths, by summing the anomalous-child probabilities. Record integer parts at mesh depths floor((1+θ)^h) through N, with θ sufficiently small. There are 2^{o(N)} records and their reconstructed profiles at every depth j are accurate to ηj+O_η(1). This controls the error in each G and in every bounded list. For fixed positive margin and start depth retain products of records on which the reconstructed test has at least half that margin at every resolution from the start through N. They decrease in N by using the preceding mesh value at every depth. A positive margin forces c≳N by the increment bounds. At resolution N apply (3) to each retained product, choosing η sufficiently small after the margin. The resulting bandpass L¹ norms in pins and scalar sum over N. In passing from successive low-pass truncations the changes of restriction have summable integrated total variation by positivity and monotonicity. Hence the limiting restrictions have absolutely continuous pinned laws. Countably many margins, starting depths and J bounds give (2). □

## A family with full packing dimension arbitrarily close to threshold

Let d≥2 and 0<e<1/50 be rational. Put

```math
 A=3/8+e/2,\quad B=5/8,\quad C=3/4+e/2,\quad
 H=[0,A]\cup[B,C],\quad h=|H|=1/2+e .
```

Take integers N_i with N_{i−1}/N_i→0 and the relevant products with A,B,C integral. In the binary expansion of each of the d coordinates, at depths in (N_{i−1},N_i] allow both digits independently and uniformly if the depth divided by N_i belongs to H, and fix digit zero otherwise. Endpoints can be taken open on the left and closed on the right. Write S for the set of free depths. The product Cantor set carries a measure with

```math
                      m_j=n_j=d\,|S\cap[1,j]| .
```

Dyadic ambiguities are null. The lower and upper limiting ratios |S∩[1,j]|/j are h and 1. Indeed the free runs increase the ratio and the frozen runs decrease it, with limiting ratios A/B>h and h at the ends of the two frozen runs. The Hausdorff dimension is dh by the ball bound and the endpoint covers. The packing dimension is d: every positive-measure subset has upper box dimension d by the equal cell masses along the fully branching endpoints, so the countable-cover characterization applies.

For T in [A,1] the overlap

```math
              o(T)=|H\cap(T-H)|
```

satisfies

```math
              d\,o(T) > T-|H\cap[0,T]|                                \tag{5}
```

uniformly. On [A,B] use o(T)≥2A−T; the smallest margin for d=2 is 5A−3B=5e/2. On [B,C] use 2A−T+2(T−B), since C≤2A and T−B≤A. The inactive length B−A is constant here. On [C,1] the reflected upper interval is contained in [0,A] since 1−B≤A, so the overlap is at least 2(C−B). The margin there is at least 4(C−B)−(1−h)=3e.

At every N between A N_i and N_i take c=N and partition the pin depths at all changes of free status on either side, with source depths reflected across N. Ignore the two portions of total size O(N_{i−1}+1) touching the earlier history, using the trivial −l bound there. This costs only a bounded number of blocks. When both sides branch the gain per depth is d−1. With source alone branching it is ≥0, and with source frozen it is ≥−1. Hence the gain divided by N_i is at least the left minus right side of (5), up to o(1), with T=N/N_i. For N just after N_i up to (1+δ)N_i the same estimate with the final partition continued by a short interval loses O_d(δ) in normalized gain: every endpoint changes by at most δN_i and the profiles are d-Lipschitz in integer depth. Choose δ small. For (1+δ)N_i≤N≤A N_{i+1} take c=N−N_i and a single block. The source is fully branching there, giving gain at least n_c−c≥(dh−1−o(1))c, positive by the lower limiting ratio. This proves (2) at all scales. After passing to any fixed separated dyadic product and rescaling, changing finitely many initial depths only changes these bounds by O(1) per block. Cover off the null diagonal by countably many such products. The conclusion is pinned absolute continuity almost everywhere for this same measure used at both ends.

At N=N_i the tests of profile.md can both fail. With any constant directional exponents u,v≤dh the late-source growth per suffix in the second half is at most d(C−B)/(1−B)+o(1) times the suffix length for suffixes meeting the free run (and zero later). This is below d−dh, so the first test has no linear gain. In the pin test no step starting after C N_i has positive W. A step starting earlier ends by (1+C)N_i/2, by that test's length constraint. The total W is at most u(1+C)N_i/2. But h(1+(1+C)/2)<1 for e<1/50. Thus the second test also fails. The example uses highly nonregular sets and does not rely on recovering a regular positive-dimensional subset.

## Optional directional upgrade, mixing the two tests block by block

On a separated metric product with the quantitative preparation of [profile.md](../geo_radial/profile.md), one may also use the following **smaller** value in place of K on any individual block with 2b−a≤N:

```math
 K_* =\min\left(K,\;P-W(a,b),\;\max(0,n_b-vb)\right),\qquad
 W(a,b)=\min_{a\le h\le b}(n_h-n_a+u(b-h)).
```

Here u is the exponent of directions to sources at each pin and v the reverse exponent. Other blocks can be arbitrarily long and there is still no monotonicity constraint on lengths. The assertion is on the limiting prepared relation Γ. For this variant use the usual reversible metric and unshifted D, so the dual unit direction at x is a smooth bi-Lipschitz function of the direction to y.

To prove this, split each profile product further into the at most R^{O(ξ)} disjoint products from Γ_N; keep the original logs. On each such product let μ′,ν′ denote the actual restrictions. The source parent A at depth N−b, pin parent C at depth a and pin child P_j at depth b define spatial centres x_A and y_j. The block masks below either retain or remove a whole such row for that A, independently of the frequency coordinate. They depend only on these tree indices. In the complementary transport simply insert the mask into the sampled matrix **at this single step**. Earlier factors have already been inserted during the transfer of the inputs to this matrix. For each fixed finest input and output the final amplitude is exactly the product of the masks along its unique path. Thus no dependence of an earlier angular cutoff on a later integration variable has to be differentiated.

Write w_x(y)=d_xD(x,y). On C the difference w_x(y)−w_x(y′) varies by at most O(2^{−(N−b)−a})=O(2^{-b}) as x moves in A, by a mixed derivative bound. Moving y or y′ within its own child also costs O(2^{-b}). We establish the following occupancy estimate for the retained rows:

```math
 \#\{j:w_{x_A}(y_j)\in B(w,2^{-b})\}
       \lesssim R^{O_d(\sigma+\eta)}2^{\min(P-W(a,b),\,\max(0,n_b-vb))}.    \tag{6}
```

In (6) count only spatial children of the same C, not the separate τ children. Any fixed aperture change is allowed. The use of differences rather than individual directions matters when b>N/2.

For the first bound put at each occupied pin child centre its original level-b cell mass under ν, calling this discrete law ζ. Every mass is at least a constant times 2^{-n_b−ηN}, and a ball of radius O(2^{-h}) has ζ-mass at most O(2^{-n_h+ηN}) for h≤b. For each y in the restricted product, integrate

```math
       \zeta\{y': |w_x(y)-w_x(y')|\le C_0 2^{-b}\}
```

over x in its good section G_N. This is at most

```math
           O((N+1) R^{\sigma+\eta}2^{-n_a-W(a,b)})
```

when y′ is required to lie in C. In fact, on the annulus |y−y′| comparable to 2^{-h}, the direction at y toward x must be within O(2^{h−b}) of either direction along the ray from y to y′, by the two-cap observation of main.md §2. Use the u-cap estimate and sum from h=a−O_d(1) to b, using the ball bound also at the smallest separation. Fixed changes of h at the start are harmless by the profile increment bound with an additional O(η) power loss, or simply by covering C with a fixed number of level-a cells.

Remove a row when the ζ mass of y′ in C with |w_{x_A}(y_j)−w_{x_A}(y′)|≤10·2^{-b} exceeds R^{3σ+3η}2^{-n_a-W(a,b)}. Choose C₀ larger than all centre errors. Every good pair removed violates the same mass estimate with C₀ at its actual x,y. Markov loses O(R^{-σ}) for large N. Centring an enlarged cap at any retained row proves the first bound of (6).

For the second bound discard occupied pin children for which ν′(P_j)<R^{-σ}ν(P_j), at total cost R^{-σ} per product. Also require

```math
 (\mu'\times\nu')((A\times P_j)\cap G_N)\ge \tfrac12\mu'(A)\nu'(P_j).
```

The deleted cost for this condition is at most twice the mass of the complement of G_N inside the restricted product. Given a cluster of retained rows as on the left of (6), at each x∈A all their actual pin points have directions in a common cap of radius O(2^{-b}), whose centre may depend on x. Apply the v-cap estimate on G_N and integrate in x on A. Cancelling μ′(A)>0, the cluster has total ν′ mass at most O(R^σ 2^{-vb}). Each member costs at least a constant times R^{-σ−η}2^{-n_b}, proving (6).

To see the operator estimate, extend the input x-grid to the full grid and use the same smooth reproduction bound as for (4), only on x, at bandwidth O(L) after rescaling and removing the common pure x phase. This step costs O(L^d) in squared norm. The Gram kernel in smooth x-volume for rows (y_j,τ_j),(y_k,τ_k) is bounded by

```math
 C_D(1+2^b(|\tau_j-\tau_k|+
          |w_{x_A}(y_j)-w_{x_A}(y_k)|))^{-D}.
```

Indeed the gradient at the parent centre in scaled x coordinates is comparable to the indicated quantity without the 1 by dual polar coordinates. Its variation and all higher derivatives are O(1), since R·side(A)^2·side(C)≤1. A bounded gradient uses the trivial estimate, and otherwise repeated integration by parts applies. Reproduction error decays by any power of L after increasing its order, uniformly because all pure x terms shared by the two rows can be removed first. Schur summation using (6), covering larger balls by polynomially many smaller ones and counting the separate τ-grid, gives the desired second bound of (4) with K_* in place of K, up to R^{O_d(σ+η)}. The original direct and sliced bounds of (4) also apply to this row submatrix.

The total mask error, integrated against μ×ν, is power-small: there are boundedly many blocks and R^{O(ξ)+o(1)} products, so take ξ≪σ. The G_N complement costs add over the disjoint products at most a bounded number of times. At each N the unmasked target is the decreasing profile test intersected with Γ_N. For its bandpass use (3) for the masked approximation and the uniform L¹ convolution bound on the discarded mass; choose σ,η small after the strict margin and block count. The monotone passage is unchanged. This proves the upgrade.

For the two-run Cantor family the pinned conclusion on each fixed separated dyadic product is quantitative. There are no directional or profile discards for the unmodified laws, and (3) gives integrated bandpass L¹ decay O(2^{-γN}) for some γ>0. Interpolating with the pointwise O(2^N) bound gives a density in L^{1+δ} of the joint pin and scalar law relative to ν times length for every 0<δ<γ. Choosing a bandpass multiplier identically one on the target dyadic shell, the supremum of the Fourier transform of each pinned law there is bounded by the same bandpass L¹ norm. Markov and summation give power Fourier decay at almost every pin on each fixed patch. Moreover both marginal laws may be replaced by any compactly supported probability measures having the same free and frozen depth **counts** with uniform bounded or 2^{o(N)} losses in all inverse cell logarithms through depth N. The proof only uses the counts and local mixed rank. In particular the frozen digits may be chosen differently and depend on previous digits, provided the cell conventions and mass counts hold.
