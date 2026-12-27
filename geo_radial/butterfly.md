# Complementary tree norms for a phase with delayed transverse coordinates

Let $R\to\infty$, $Q=R^p$, $p>0$ fixed, $k,m\ge1$, $d=k+m$. Let $X,Y$ be bounded supports in coordinate rectangles in $\mathbb R^k\times\mathbb R^m$. Write $\pi$ for the first $k$ coordinates (horizontal) and use dyadic cubes of physical side $R^{-t}$ at depth $t$, with rounding of the index to the nearest integer. Assume outside a set of depths in $[0,p]$ of total length $\epsilon$ one has finitely many disjoint intervals on which the following holds: for each parent cube at the left endpoint, its occupied children at the right endpoint meet at most $R^{o(1)}$ horizontal grid cells at that right depth. The same condition holds for the other support, with its own finite list. The lists may depend on $\epsilon$ and the limiting profiles, but their size is bounded independently of $R$. The two lists need not coincide. Dyadic endpoint changes by bounded factors cost only constants. We also allow horizontal cardinality bounds $R^{\epsilon'}$ if the sum of the exponent losses over all blocks is arbitrarily small.

Let $\alpha,\beta$ be arbitrary finite positive measures on $X,Y$ with masses $a_0,b_0$. Let $a_p,b_p$ be upper bounds on individual masses of depth-$p$ cubes. Let $\Phi(x,y)$ be smooth, with mixed spatial derivatives bounded to each required finite order, and the $m$-by-$m$ matrix of mixed second derivatives in the **vertical** variables uniformly invertible. It suffices that on every product box under consideration it stay close enough to an invertible matrix that averaging along any segment preserves the lower singular bound. Uniform derivative and inverse losses $R^{o(1)}$ or fixed powers of a quantity $\eta^{-1}=R^\omega$ are permitted, at the cost specified below. Pure terms depending on only one variable can be discarded for free. For measurable $|f|,|g|\le1$,

```math
 \left|\iint e^{iQ\Phi(x,y)}f(x)g(y)\,d\alpha(x)d\beta(y)\right|
 \ \le\ R^{O_d(\epsilon)+o(1)}Q^{m/2}(a_0 b_0 a_p b_p)^{1/2}.            \tag{1}
```

With polynomial derivative losses there is also a factor $\eta^{-C}$ where $C$ may depend on the fixed number of blocks and on the derivative losses. Choose $\omega$ after those. In fact the same estimate is an unweighted operator bound from the vector of small $X$-cell masses to the vector of $Y$-cell outputs; in particular $a_0a_p,b_0 b_p$ may be replaced by the sums of squared absolute cell masses.

## The local sampled matrix bound

For a horizontal-poor interval common to both lists in complementary order, let $t<t'$ be its endpoints in the first variable and use $p-t'<p-t$ in the other. Fix parent cubes $A$ of depth $t$ and $B$ of depth $p-t'$. Their sizes are $\alpha_* \asymp R^{-t}$ and $\beta_*\asymp R^{-p+t'}$. Let $L=R^{t'-t}$; then $Q\alpha_*\beta_*\asymp L$. The matrix

```math
 \left(e^{iQ\Phi(x_i,y_j)}\right)_{j,i},
```

where $x_i,y_j$ are the centres of the occupied children of $A,B$, has unweighted $\ell^2\to\ell^2$ norm $O(R^{o(1)}L^{m/2})$. Indeed group the children by the horizontal coordinates of their centres. For each fixed horizontal pair the vertical centres are subsets of grids at mesh comparable to $L^{-1}$ after rescaling the parent cells. Remove pure row and column phases. The remaining phase is $L$ times a function on unit boxes with bounded derivatives and nondegenerate mixed vertical derivative, by integration of the mixed derivative on rectangles. The continuous $m$-dimensional oscillatory operator has norm $O(L^{-m/2})$ by the usual $TT^*$ proof: after taking a smooth enlargement, the inner kernel is $O_j((1+L|u-u'|)^{-j})$ by integration by parts and Schur. Constants can be bounded by fixed powers of the assumed derivative and inverse bounds.

For precision on sampling, let the continuous kernel be smoothly cut off to be one in amplitude on the product box. Its Fourier transform outside a sufficiently large fixed multiple of $L$ in the $2m$ variables is rapidly decreasing, by nonstationarity. Thus reproduce the kernel using smooth low-pass convolution in both variables, at the cost of a pointwise $O_J(L^{-J})$ error, with polynomial loss in the derivative bounds. More explicitly, if the normalized derivative bounds are $C_j \eta^{-C_0(j+1)}$, enlarge the frequency cutoff by $\eta^{-C_1}$ with $C_1$ fixed large. The convolution map from point masses on a separated mesh to $L^2$ has norm at most $\eta^{-O(1)}L^{m/2}$ by the off-diagonal decay of the Gram kernel and summation over the mesh. Applying it on both sides of the continuous operator gives $\eta^{-O(1)} L^{m/2}$. Taking fixed $J>2m$ handles the error by the matrix size. The same estimate follows by using the normalized smooth phase directly when $L$ is bounded. Summing over horizontal choices gives the claimed bound. On intervals without the projected hypothesis use instead the trivial entry bound and cardinality, costing $O(L^d)$.

## Transfer along complementary grids

Refine the first list together with the reflection $t\mapsto p-t$ of the second one, using all endpoints and $0,p$. On a subinterval of a good interval the bound on horizontal children still holds: take the original ancestor and project its final horizontal cells back to the intermediate depth. Thus all but at most $2\epsilon$ total length use the good bound. Fix a sufficiently large derivative order $J>d+2$. For a source cell $A$ and a complementary cell $B$ put

```math
 F_{A,B}(y)=\int_A e^{iQ(\Phi(x,y)-\Phi(x_A,y))} f(x)\,d\alpha(x)
```

on a fixed enlargement of $B$, where $x_A$ is the centre. Use the $C^J$ norm in the rescaled $B$ variables, and take the square sum of these norms over the occupied complementary cell pairs. At the starting depth $t=p$ this norm is $O((\sum_i\alpha(A_i)^2)^{1/2})$ because $Q\,\mathrm{diam}(A)\lesssim1$, so phase derivatives in $y$ are bounded by the mixed derivative. The final pairing at $t=0$ costs at most $(\sum_j\beta(B_j)^2)^{1/2}$ by Cauchy–Schwarz and the bound on each complementary output, allowing fixed constants for root boxes.

In a step from $t'$ back to $t$, keep $A,B$ as in the local bound and write $A_i,B_j$ for their children. For $y$ inside the enlarged $B_j$,

```math
 F_{A,B_j}(y)=
 \sum_i e^{iQ(\Phi(x_i,y)-\Phi(x_A,y))} F_{A_i,B}(y).
```

We claim that the square-sum norm over $j$ is bounded by the local sampled matrix norm times a fixed constant times the input square-sum norm over $i$. The constant is independent of the scale ratio $L$. To see this, first evaluate at $y=y_j$. The phase matrix there is the local one up to row factors. For $y=y_j+\beta_j z$ with $\beta_j=\mathrm{side}(B_j)$, the residual exponent after this evaluation is

```math
 iQ[\Phi(x_i,y_j+\beta_j z)-\Phi(x_A,y_j+\beta_j z)
                         -\Phi(x_i,y_j)+\Phi(x_A,y_j)] .
```

As a function of the normalized $x_i$ position in $A$, this has all requisite bounded derivatives, also after differentiation in $z$, since $Q\alpha_*\beta_j=O(1)$. For each derivative up to order $J$ in $z$, the exponential of the residual has a Fourier expansion in the normalized $x_i$ position with coefficients $O((1+|k|)^{-d-1})$ uniformly in $j,z$, after a smooth extension. All needed constants are polynomial in the fixed derivative bounds. Each Fourier mode gives a column factor times a bounded row factor.

The same assertion for $F_{A_i,B}(y)$ itself requires care to avoid loss of derivatives when iterating. For a derivative of order $h\le J$ in $z$, either $h\le J-d-1$ and one expands the derivative in Fourier series in the normalized $B$ variable, with coefficients bounded by $C(1+|k|)^{-d-1}\|F_{A_i,B}\|_{C^J}$, or $h>J-d-1$ and one uses its trivial bound $C L^{-h}\|F_{A_i,B}\|_{C^J}$. In the latter case the trivial entry bound costs at most $C L^d$ in the square-sum estimate, which is absorbed by $L^{-h}$ upon taking $J\ge 2d+2$. In the former case the Fourier coefficients are column entries and the evaluated exponentials are bounded row factors. For each row the evaluation point $z$ can be chosen separately, as can the derivative being tested (or sum over the finitely many derivative choices). Summing the absolute Fourier coefficient bounds now proves the claim, using the local **upper bound** on the sampled norm, which is at least one. All extensions can be carried out inside fixed enlargements of the parent; an enlargement by a sufficiently small fixed multiple of each sidelength nests for genuine dyadic children. The derivatives in the high-order trivial bound are taken only on the prescribed domain.

Each incoming or outgoing pair of indices belongs to one such block, so the estimates combine by square summation over $A,B$ without a multiplicity cost. Multiplying the bounds over the fixed list gives $Q^{m/2}$ times the losses on at most $2\epsilon$ of the depth interval and the finite constants. This proves (1).


## Full-width version

Suppose the first support has projected child counts on $[0,p]$ with the stated exception of total length $\epsilon$, while the second support has them only on $[b,p]$ with $\epsilon$ loss there, $0\le b\le p$. Then the factor $Q^{m/2}$ in (1) can be replaced by

```math
                      Q^{m/2} R^{k b/2}.                              \tag{2}
```

Indeed in each block of scale ratio $L$ wholly over the initial interval of the second variable, fix a horizontal coordinate of the second children. The local estimate still supplies $O(L^{m/2})$ up to the same losses. There are $O(L^k)$ distinct horizontal coordinates there. Their outputs are disjoint, so the cost is only $O(L^{k/2})$ by square summation (if the order of the two factors is swapped, use Cauchy–Schwarz on the concatenated inputs). This is also valid for the matrix bounds in the transfer step. All exceptional unsubdivided lengths together cost $R^{O_d(\epsilon)}$ and splitting at $b$ introduces just one extra endpoint.
