# A regular source and arbitrary pins

This is a separate argument from [pinned.md](pinned.md). No packing or covering assumption on the pins occurs. The local metric is smooth Riemannian or smooth off-zero strongly convex Finsler (one may use either oriented distance, with the two direction conventions of [oriented.md](../riem/oriented.md)). Work inside a small convex coordinate ball. Use the local sphere of covectors at the source even when pins are remote within that ball.

**Theorem.** Let $\mu,\nu$ be nonzero finite measures in this ball with Frostman exponents $s,t>0$ respectively. Suppose $\mu$ is carried by countably many sets of upper box dimension $\le b$ and

```math
                 2s+\min(s,t,d-1)>d+b .                       \tag{12}
```

Then for $\nu$-almost every pin $y$ the image of $\mu$ by $x\mapsto D(x,y)$ is absolutely continuous. The assertion also holds for $D(x,y)+f(x)+g(y)$ where $g$ is any Borel function and the source shift satisfies, on its support, for some $\rho>0$,

```math
 |f(x)-f(x')|\le(1-\rho)\min(D(x,x'),D(x',x)).
```

The order of quantifiers allows the exceptional pins to depend on the functions.

**Set consequence.** For a local Borel source $E$ with $a=\dim_H E$, $b=\dim_P E$ and $2a+\min(a,d-1)>d+b$,

```math
 \boxed{\quad \dim_H\{y:\mathcal L^1\{D(x,y):x\in E\}=0\}\le d-2a+b .\quad}               \tag{13}
```

In particular if $a=b>d/2$, the bad pin dimension is at most $d-a$. In dimension two with $a>1$ the condition is $b<2a-1$. One may also include the shifts above. These are local assertions. For Euclidean distances or smooth strongly convex norms on $\mathbb R^d$ the same assertions hold globally, by countable bounded restrictions and fixed dilations.

To see (13), take any $t>d-2a+b$ and $s<a$ sufficiently close to $a$ to have (12) with a slightly enlarged $b$. Choose a compact source subset of dimension $>s$ and a supported $s$-Frostman probability there. Use the countable upper-box characterization of packing dimension on the source. The bad pins for the original set lie in the Borel set of bad pins for the compact source (compact images vary continuously in Hausdorff metric after ignoring the pin translation). This set cannot carry a $t$-Frostman probability by the theorem. Send $t$ down to the stated bound.

### Proof

By restriction, take separated small patches and probability measures. Take upper box dimension for the source support $\le b$, passing to closures and compact restrictions. Choose a noninteger $u$ with $d-2s+b<u<\min(s,t,d-1)$ and write $k=\lceil u\rceil$. Necessarily $s+t>d$ as $b\ge s$. Ignore the translation $g(y)$.

Use §1 and §5 of [pinned.md](pinned.md), with the roles interchanged in the preparation, to obtain a relation $\Gamma$ approximated by $\Gamma_N$, and $G_N\subset\Gamma_N$, with

```math
 (\mu\otimes\nu)(\Gamma\triangle\Gamma_N)+(\mu\otimes\nu)(\Gamma_N\setminus G_N)\lesssim R^{-c},
 \quad R=2^N .
```

For any sufficiently small fixed $\sigma>0$ the pushforward at each source $x$ of the pins in $(G_N)_x$ by the direction $y\mapsto\pi_x(y)$ has mass at most $CR^\sigma r^u$ in caps of radius $R^{-1}\le r\le1$. These directions use the metric for geodesics starting at the source. The coarse filter can be taken constant on source cubes of depth $\lfloor\omega N\rfloor$ for any small fixed $\omega<1/4$, using [plates.md](../riem/plates.md) and [radial.md](radial.md). The transverse-patch cases use the full product as $\Gamma_N$. A countable such cover up to null sets suffices, since the diffuse relations approach full measure as their starting depth increases. No box regularity was used for the preparation. For pairs tangent on both smooth $k$-patches use directly the last estimate in §5 of [pinned.md](pinned.md), $R^{k+1-s-t}$, which is summable. With the rough shift one uses the last argument of [rough.md](../riem/rough.md) instead: in the kernel on $(y,r/R)$, use the unmodified angular derivative and the strict bound on radial increments of $f$ for nonstationarity, yielding the same $R^{k+1-s-t}$ with $t$ for the pin measure. All these reductions apply to the directed metric by reversing the orientation at the other endpoint.

Let $l=2^{-\lceil N/2\rceil}$, $H=Rl\asymp R^{1/2}$. For each occupied dyadic source cube $Q$ of side $l$ put $\mu_Q=\mu|_Q/\mu(Q)$, choose a support point $z\in Q$ and put

```math
 \Omega_Q=\{y:\mu_Q((G_N)^y)\ge1/2\}.
```

Then $\sum_Q1_Q(x)1_{\Omega_Q}(y)$ approximates $1_\Gamma$ with integrated $L^1$ error $O(R^{-c})$. Indeed $\Gamma_N$ is constant on $Q$ at each fixed $y$, and where an admitted pin was rejected at least half the source mass of that cube was lost from $G_N$. Crucially the covector $p_y=d_xD(z,y)$ on the (possibly reflected) dual unit sphere at $z$, for $y\in\Omega_Q$, now has a cap law $\beta_Q$ under $\nu|_{\Omega_Q}$ satisfying

```math
              \beta_Q(B(p,r))\lesssim R^\sigma r^u\qquad(H^{-1}\le r\le1).
```

In fact $p_y$ is a smooth uniformly bi-Lipschitz function of the direction at $z$ by the Legendre map, and replacing $z$ by $x\in Q$ changes this direction by $O(l)=O(H^{-1})$. Average over $x$ in the cube, using the half-mass condition and the full cap laws at these $x$.

Write $\lambda_{y,Q}$ for the image of $\mu_Q$ under $D(x,y)+f(x)$. We claim

```math
 \int_{\Omega_Q}\int_{R/2}^{2R}|\widehat\lambda_{y,Q}(r)|^2\,dr\,d\nu(y)
 \lesssim l^{-1}R^\sigma H^{d-u-s}\frac{l^s}{\mu(Q)} .                      \tag{14}
```

For $x=z+lv$ let $\alpha$ be the law of $v$ and $F(v)=(f(z+lv)-f(z))/l$. Then $\alpha$ obeys an $s$-ball bound with constant $C l^s/\mu(Q)$. The phase, after removal of a term independent of $v$, is

```math
          rl(p_y\cdot v+F(v))+rl^2 E_y(v),
```

where $E_y$ is smooth with bounded derivatives of every fixed order in a fixed enlargement, by separation. Expand the exponential of the final term into a Fourier series in $v$ after a smooth cutoff. Its coefficients are bounded by $C_m(1+|j|)^{-m}$ uniformly for $r\asymp R$, since $Rl^2\le1$. Taking the triangle inequality leaves the problem of bounding, for $|a|\le1$ independent of $r,y$,

```math
 \int_{H/2}^{2H}\int \left|\int a(v)e^{i\tau(p\cdot v+F(v))}\,d\alpha(v)\right|^2 d\beta_Q(p)\,d\tau.
```

The change of radial variable $\tau=rl$ is responsible for $l^{-1}$ in (14).

With smooth surface volume instead of $\beta_Q$, this is $O(H^{1-s}l^s/\mu(Q))$. To check it, smoothly enlarge the annulus and integrate by parts in $(\tau/H,p)$ in the squared integral. For $v\ne v'$ the phase gradient has norm at least $c H|v-v'|$. Indeed on the dual sphere the linear functional $p\mapsto p\cdot(v-v')$ has an angular derivative bounded below by a fixed multiple of $|v-v'|$ except near its two extrema. There its absolute value is at least $(1-\rho/4)$ times the corresponding norm of $v-v'$ or its negative. Throughout the small cube, both directed distances divided by $l$ are approximated by the two frozen norms with relative error $O(l)$ (compare on a fixed enlargement of the cube and use norm equivalence to exclude longer paths). Thus $F(v)-F(v')$ cannot cancel the radial derivative. Higher derivatives in the integration variables are $O_m(H|v-v'|)$. The kernel is therefore $O_M(H(1+H|v-v'|)^{-M})$, giving the stated bound.

The change to $\beta_Q$ costs at most $C R^\sigma H^{d-1-u}$ in the squared estimate. Indeed on smooth sphere charts the localized angular function has Fourier transform $O_M((1+|\eta|)^{-M})$ for $|\eta|>C H$ by nonstationarity in the angular variable. Reproduce the low frequencies by smooth convolution at scale $H^{-1}$ and use Cauchy–Schwarz followed by the cap bound against the absolute convolution kernel. Errors are smaller than any prescribed power and $l^s/\mu(Q)\gtrsim1$. This proves (14).

For a smooth dyadic bandpass kernel $\psi_R$, each $\lambda_{y,Q}$ is supported in an interval of length $O(l)$ by the Lipschitz condition. Its convolution with $\psi_R$ has $L^1$ norm outside a fixed enlargement of this interval $O_M(H^{-M})$ by rapid decay. Thus Cauchy–Schwarz in the interval and in the pin measure, with Plancherel and (14), gives

```math
 \int_{\Omega_Q}\|\psi_R*\lambda_{y,Q}\|_1\,d\nu(y)
       \lesssim \left(R^\sigma H^{d-u-s}\frac{l^s}{\mu(Q)}\right)^{1/2}+O_M(H^{-M}).
```

The factor $l^{1/2}$ from the actual length of the interval cancels the $l^{-1/2}$ from the radial change of variables. No summation in squared norm over different cells is needed. Sum with weights $\mu(Q)$ and use Cauchy–Schwarz and the bound $l^{-b-o(1)}$ on the number of cubes. For the fixed restriction $\lambda_y$ associated with $\Gamma$ this proves

```math
  \int\|\psi_R*\lambda_y\|_1\,d\nu(y)
   \lesssim R^{-c} + \big(R^\sigma H^{d-u-s}l^{s-b-o(1)}\big)^{1/2}.
```

The first term uses the uniform $L^1$ norm of the kernel and the pair approximation. Since $d-u-2s+b<0$, both terms are power-small for $\sigma$ chosen first sufficiently small. This gives absolutely continuous pinned measures and even $L^{1+\delta}$ densities on the indicated positive restrictions by the summation in §4 of [pinned.md](pinned.md).
